#!/usr/bin/env python3
"""Standalone verifier of an upper-bound certificate  r_k(N) <= m - 1  made by cnc3.py + cover.py.

It imports nothing from this lane (standard library only) and reads only files:
    RUN/root.cnf       the root formula F0
    RUN/root.map.json  which DIMACS variable stands for "p(i) >= j"   (p(i) = |S ∩ [1,i]|; variable i <= N is "i in S")
    RUN/cover.cnf      the cover formula
    CAPS               the table of assumed upper bounds r_k(L) <= cap(L), L < N
    (RUN/nodes.jsonl   only with --leaves log)

usage: verify_cert.py RUN k N m CAPS [--leaves all | log | <n>] [--pair lrat|drat] [--procs P] [--seed s] [--tl seconds]
       verify_cert.py RUN k N m CAPS --audit-only      (step 1 alone; needs only root.cnf and root.map.json)

What it checks
  1. AUDIT of root.cnf.  Claim: if S is a k-AP-free subset of [1,N] with exactly m elements, and every window of
     L < N consecutive integers holds at most cap(L) elements of S, then S or its mirror image N+1-S satisfies every
     clause of root.cnf under x_i = [i in S], var(i,j) = [p(i) >= j].  Each clause is checked on its own:
       * AP clause: k negative x-literals whose indices form an arithmetic progression; or
       * difference clause: its negation is a set of bounds on p-values (x_i = 1 means p(i) - p(i-1) = 1, x_i = 0 means
         p(i) = p(i-1)) that contradicts the facts
             p(0) = 0,  p(N) = m,  0 <= p(b) - p(a) <= min(b - a, cap(b - a))  for a < b  (cap only for b - a < N),
             p(h) >= m - max p(N-h),  p(N-h) >= m - max p(h)      (h = N // 2; consequences of the next line)
         (difference constraints: contradiction = negative cycle, decided exactly); or
       * symmetry clause: its negation forces p(h) + p(N-h) < m.  Of S and its mirror image at least one has
         p(h) + p(N-h) >= m (the mirror has p'(i) = m - p(N-i)), and that one is the set the claim is about.
     A clause in none of the classes fails the audit.  The map is not trusted: any map from variables to pairs (i,j)
     defines an assignment for S, and the audit proves that this assignment satisfies the formula.
     Consequence: if root.cnf is unsatisfiable, no such S exists; a k-AP-free set with more than m elements would
     contain one with exactly m, so r_k(N) <= m - 1, given r_k(L) <= cap(L) for L < N.
  2. COVER.  Every clause of cover.cnf is a clause of root.cnf or an "extra" clause; cover.cnf is refuted by CaDiCaL
     and the LRAT proof is accepted by lrat-check (cover.py used kissat + drat-trim for the same formula).
  3. LEAVES.  For an extra clause C, root.cnf plus the unit clauses "not l" (l in C) must be unsatisfiable.  Then
     root.cnf implies C, and with 2. root.cnf is unsatisfiable.  No tree structure is needed or trusted.
       --leaves all   re-prove every extra clause now (--pair lrat: CaDiCaL + lrat-check, drat: kissat + drat-trim);
       --leaves <n>   re-prove a random sample of n and say so;
       --leaves log   (default) match every extra clause to a record of RUN/nodes.jsonl with res UNSAT and
                      "drat": "VERIFIED", i.e. trust the checker verdicts logged during the run (cube literals are
                      rebuilt from the record's fixes with the map's lo/hi tables).
Exit code 0 iff every step passes; the last line says which leaf mode was used.
"""
import argparse, json, os, random, subprocess, sys, tempfile, time
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
SOLV = os.path.join(HERE, 'solvers')
INF = 10 ** 9


def read_cnf(path):
    cls = []; nv = 0
    for line in open(path):
        if line.startswith('p'):
            nv = int(line.split()[2]); continue
        if line.startswith('c') or not line.strip():
            continue
        t = [int(x) for x in line.split()]
        assert t[-1] == 0, 'clause line without final 0'
        cls.append(tuple(sorted(set(t[:-1]))))
    return nv, cls


def read_caps(path):
    t = {0: 0}
    for line in open(path):
        line = line.strip()
        if line and not line.startswith('#'):
            a, b = line.split()[:2]; t[int(a)] = int(b)
    return t


def floyd(d):
    n = len(d)
    for k in range(n):
        dk = d[k]
        for i in range(n):
            dik = d[i][k]
            if dik >= INF:
                continue
            di = d[i]
            for j in range(n):
                v = dik + dk[j]
                if v < di[j]:
                    di[j] = v
    return d


def audit(root, mp, k, N, m, cap):
    """returns (counts by class, list of failing clauses)"""
    c2v = {}
    for key, v in mp['c'].items():
        i, j = map(int, key.split(','))
        assert N < v and v not in c2v, 'map: variable used twice or inside the x range'
        assert 0 <= i <= N and 1 <= j <= m, 'map: pair out of range'
        c2v[v] = (i, j)
    h = N // 2
    # facts as edges u -> v with weight w:  p(v) - p(u) <= w
    D = [[INF] * (N + 1) for _ in range(N + 1)]
    for a in range(N + 1):
        D[a][a] = 0
        for b in range(a + 1, N + 1):
            L = b - a
            D[a][b] = min(L, cap[L]) if L < N else L
            D[b][a] = 0
    D[0][N] = min(D[0][N], m); D[N][0] = -m
    floyd(D)
    assert all(D[i][i] == 0 for i in range(N + 1)), 'the facts alone are contradictory'
    up = [D[0][i] for i in range(N + 1)]            # max p(i) from the difference facts
    D[h][0] = min(D[h][0], -(m - up[N - h])); D[N - h][0] = min(D[N - h][0], -(m - up[h]))
    floyd(D)
    assert all(D[i][i] == 0 for i in range(N + 1)), 'the facts with the symmetry bounds are contradictory'

    def refuted(edges, extra=()):
        """do the facts plus these edges have a negative cycle?  second value: max p(h) + max p(N-h) < m"""
        V = sorted({0, *[u for u, v, w in edges], *[v for u, v, w in edges], *extra})
        ix = {u: t for t, u in enumerate(V)}
        d = [[D[u][v] for v in V] for u in V]
        for u, v, w in edges:
            if w < d[ix[u]][ix[v]]:
                d[ix[u]][ix[v]] = w
        floyd(d)
        if any(d[t][t] < 0 for t in range(len(V))):
            return True, False
        if extra:
            return False, d[ix[0]][ix[h]] + d[ix[0]][ix[N - h]] < m
        return False, False

    cnt = {'ap': 0, 'difference': 0, 'symmetry': 0}; bad = []
    for cl in root:
        if len(cl) == k and all(-N <= l < 0 for l in cl):
            idx = sorted(-l for l in cl); dd = idx[1] - idx[0]
            if dd > 0 and all(idx[t + 1] - idx[t] == dd for t in range(k - 1)):
                cnt['ap'] += 1; continue
        edges = []; ok = True
        for l in cl:
            v = abs(l)
            if v <= N:
                edges.append((v - 1, v, 0) if l > 0 else (v, v - 1, -1))       # negation: x_v = 0 / x_v = 1
            elif v in c2v:
                i, j = c2v[v]
                edges.append((0, i, j - 1) if l > 0 else (i, 0, -j))           # negation: p(i) <= j-1 / p(i) >= j
            else:
                ok = False
        if not ok:
            bad.append(cl); continue
        neg, _ = refuted(edges)
        if neg:
            cnt['difference'] += 1; continue
        neg, sym = refuted(edges, extra=(h, N - h))
        if sym:
            cnt['symmetry'] += 1; continue
        bad.append(cl)
    return cnt, bad


def prove(cnf, pair, tl):
    """(verdict, seconds): verdict 'VERIFIED' iff the solver says UNSAT and the checker accepts its proof"""
    t0 = time.time(); r, w = os.pipe()
    if pair == 'lrat':
        s = subprocess.Popen([os.path.join(SOLV, 'cadical'), '-q', '-t', str(int(tl)), '--unsat', '--lrat', '--no-binary', cnf, f'/dev/fd/{w}'],
                             pass_fds=(w,), stdout=subprocess.PIPE, text=True)
        c = subprocess.Popen([os.path.join(SOLV, 'lrat-check'), cnf, '/dev/stdin'], stdin=r, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    else:
        s = subprocess.Popen([os.path.join(SOLV, 'kissat'), '-q', f'--time={int(tl)}', cnf, f'/dev/fd/{w}'],
                             pass_fds=(w,), stdout=subprocess.PIPE, text=True)
        c = subprocess.Popen([os.path.join(SOLV, 'drat-trim'), cnf, '-i', '-w', '-t', '400000'], stdin=r, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    os.close(r); os.close(w)
    sout = s.communicate()[0]; cout = c.communicate()[0]
    if 's UNSATISFIABLE' not in sout:
        return ('SAT' if 's SATISFIABLE' in sout else 'UNKNOWN'), time.time() - t0
    if pair == 'lrat':
        good = c.returncode == 0 and any(x.strip() == 'c VERIFIED' for x in cout.splitlines())
    else:
        good = 's VERIFIED' in cout
    return ('VERIFIED' if good else 'NOT_VERIFIED'), time.time() - t0


ROOT_TEXT = None


def winit(root_path):
    global ROOT_TEXT
    lines = [l for l in open(root_path) if l.strip() and l[0] not in 'pc']
    ROOT_TEXT = (len(lines), ''.join(lines))


def leaf(args):
    cl, nv, pair, tl, tmpd = args
    path = os.path.join(tmpd, f'leaf_{os.getpid()}.cnf')
    with open(path, 'w') as f:
        f.write(f'p cnf {nv} {ROOT_TEXT[0] + len(cl)}\n'); f.write(ROOT_TEXT[1])
        f.write(''.join(f'{-l} 0\n' for l in cl))
    v, secs = prove(path, pair, tl)
    os.unlink(path)
    return cl, v, secs


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('run'); ap.add_argument('k', type=int); ap.add_argument('N', type=int); ap.add_argument('m', type=int)
    ap.add_argument('caps'); ap.add_argument('--leaves', default='log'); ap.add_argument('--pair', default='lrat', choices=['lrat', 'drat'])
    ap.add_argument('--audit-only', action='store_true')
    ap.add_argument('--procs', type=int, default=4); ap.add_argument('--seed', type=int, default=1); ap.add_argument('--tl', type=int, default=14400)
    a = ap.parse_args()
    run = a.run.rstrip('/'); ok = True
    cap = read_caps(a.caps)
    assert all(L in cap for L in range(a.N)), 'cap table too short'
    nv, root = read_cnf(os.path.join(run, 'root.cnf'))
    mp = json.load(open(os.path.join(run, 'root.map.json')))
    assert (mp['k'], mp['N'], mp['m']) == (a.k, a.N, a.m), 'map is for another instance'
    t0 = time.time()
    cnt, bad = audit(root, mp, a.k, a.N, a.m, cap)
    nap = sum(1 for d in range(1, a.N) for s in range(1, a.N - (a.k - 1) * d + 1))
    print(f"1. audit of root.cnf ({nv} variables, {len(root)} clauses, {time.time() - t0:.0f} s): {cnt['ap']} AP clauses (all {nap} {a.k}-term APs of [1,{a.N}]: "
          f"{'yes' if cnt['ap'] == nap else 'no, which only weakens the formula'}), {cnt['difference']} difference clauses, {cnt['symmetry']} symmetry clauses, "
          f"{len(bad)} clauses NOT justified", flush=True)
    for cl in bad[:5]:
        print('   not justified:', cl)
    ok &= not bad
    if a.audit_only:
        print(f"{'PASS' if ok else 'FAIL'} (audit only): root.cnf is satisfied by every {a.k}-AP-free {a.m}-subset of [1,{a.N}] or its mirror image, "
              f"given r_{a.k}(L) <= cap(L) for L < {a.N} from {os.path.basename(a.caps)}")
        sys.exit(0 if ok else 1)
    # 2. cover
    nv2, cover = read_cnf(os.path.join(run, 'cover.cnf'))
    rs = set(root)
    extra = sorted(set(cl for cl in cover if cl not in rs))
    assert nv2 <= nv, 'cover.cnf has variables root.cnf does not have'
    v, secs = prove(os.path.join(run, 'cover.cnf'), 'lrat', a.tl)
    print(f"2. cover.cnf: {len(cover) - len([c for c in cover if c not in rs])} clauses of root.cnf and {len(extra)} extra clauses; "
          f"CaDiCaL + lrat-check: {v} ({secs:.1f} s)", flush=True)
    ok &= v == 'VERIFIED'
    # 3. leaves
    if a.leaves == 'log':
        lo, hi = mp['lo'], mp['hi']; cv = {tuple(map(int, key.split(','))): var for key, var in mp['c'].items()}
        have = set()
        for line in open(os.path.join(run, 'nodes.jsonl')):
            if not line.strip():
                continue
            r = json.loads(line)
            if not (r['res'] in ('UNSAT', 'UNSAT_BOUNDS') and r.get('drat') == 'VERIFIED'):
                continue
            units = []
            for f in r['fixes']:
                if f[0] == 'x':
                    units.append(f[1] if f[2] else -f[1]); continue
                i, val = f
                for j, want in ((val, True), (val + 1, False)):
                    if j <= lo[i]:
                        cst = True
                    elif j > hi[i]:
                        cst = False
                    else:
                        units.append(cv[(i, j)] if want else -cv[(i, j)]); continue
                    if cst != want:
                        units = None; break
                if units is None:
                    break
            if units is not None:
                have.add(tuple(sorted(set(-u for u in units))))
        miss = [cl for cl in extra if cl not in have]
        print(f"3. leaves (log): {len(extra) - len(miss)} of {len(extra)} extra clauses are negated cubes of records with a logged checker verdict "
              f"VERIFIED; {len(miss)} without one", flush=True)
        ok &= not miss; mode = 'leaf verdicts taken from the run log'
    else:
        todo = list(extra)
        if a.leaves != 'all':
            random.Random(a.seed).shuffle(todo); todo = todo[:int(a.leaves)]
        tmpd = tempfile.mkdtemp(prefix='verify_cert_', dir=os.environ.get('TMPDIR'))
        good = 0; cpu = 0.0; t0 = time.time(); n = 0
        with ProcessPoolExecutor(max_workers=a.procs, initializer=winit, initargs=(os.path.join(run, 'root.cnf'),)) as ex:
            for cl, v, secs in ex.map(leaf, [(cl, nv, a.pair, a.tl, tmpd) for cl in todo]):
                n += 1; cpu += secs
                if v == 'VERIFIED':
                    good += 1
                else:
                    print('   PROBLEM:', v, cl, flush=True)
                if n % 200 == 0:
                    print(f"   ... {n} of {len(todo)} leaves, {good} verified, {cpu:.0f} s of solver+checker time", flush=True)
        os.rmdir(tmpd)
        pairname = 'CaDiCaL + lrat-check' if a.pair == 'lrat' else 'kissat + drat-trim'
        print(f"3. leaves ({'all' if a.leaves == 'all' else 'random sample'}): {good} of {len(todo)} re-proved by {pairname} "
              f"(of {len(extra)} extra clauses; {cpu:.0f} s, wall {time.time() - t0:.0f} s)", flush=True)
        ok &= good == len(todo)
        mode = f"all {len(extra)} leaves re-proved now" if a.leaves == 'all' else f"a sample of {len(todo)} of {len(extra)} leaves re-proved now"
    top = ', '.join(f"{L}:{cap[L]}" for L in range(max(1, a.N - 6), a.N))
    print(f"{'PASS' if ok else 'FAIL'}: r_{a.k}({a.N}) <= {a.m - 1}, given r_{a.k}(L) <= cap(L) for L < {a.N} from {os.path.basename(a.caps)} "
          f"(last entries {top}); {mode}")
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

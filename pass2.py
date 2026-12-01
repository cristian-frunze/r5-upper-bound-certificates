#!/usr/bin/env python3
"""Second pass over finished upper-bound certificates  r_k(N) <= m - 1: every cube proved again.  Resumable.

usage: pass2.py CONFIG.json OUT [--procs P] [--tl1 s] [--tl2 s] [--heavy s] [--heavy-cap H] [--only RUN]

CONFIG.json is a list of runs: {"name", "dir", "k", "N", "m", "caps"}.  A run folder holds root.cnf, cover.cnf,
root.map.json and nodes.jsonl.  For each run this does what `verify_cert.py RUN k N m CAPS --leaves all` does, with
one record per job in OUT/results.jsonl so that a stopped pass goes on where it was:

  audit   `verify_cert.py --audit-only`: every clause of root.cnf is justified (AP clause, difference clause or
          symmetry clause), so a k-AP-free m-subset of [1,N] within the caps (or its mirror image) satisfies root.cnf.
  cover   cover.cnf is refuted with a checked proof, once by each pair.
  cubes   for every clause C of cover.cnf that is not a clause of root.cnf: root.cnf plus the unit clauses "not l"
          (l in C) is refuted with a checked proof.  Then root.cnf implies C, and with the cover root.cnf is
          unsatisfiable.  No tree and no record of the first run is trusted for this.

The two pairs: lrat = CaDiCaL writes an LRAT proof and lrat-check checks it; drat = kissat writes a DRAT proof and
drat-trim checks it.  The proof step is verify_cert.prove, imported unchanged.  A cube is first tried with the pair
OPPOSITE to the one in its record in nodes.jsonl (limit --tl1).  If that ends without an answer, it is tried once more
with the record's own pair (limit --tl2).  nodes.jsonl is used for nothing else than that choice and the job order.

Files in OUT: results.jsonl (one line per finished job), status.json (rewritten every 30 s), log.txt (stdout),
procs (optional: the ceiling for the number of jobs at once, read every 30 s), STOP (optional: start nothing new),
DONE (written when no job is left).  The number of jobs at once starts at the ceiling and is lowered while the user
slice is throttled or memory is short.  SIGTERM ends the pass and its solvers at once; start it again to go on.
"""
import argparse, hashlib, importlib.util, json, os, random, signal, socket, subprocess, sys, tempfile, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('verify_cert', os.path.join(HERE, 'verify_cert.py'))
vc = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(vc)

OTHER = {'lrat': 'drat', 'drat': 'lrat'}


def now():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def sha(path):
    return hashlib.sha256(open(path, 'rb').read()).hexdigest()


def say(*a):
    print(now(), *a, flush=True)


def rec_units(r, mp, cvar):
    """unit literals of a node record's cube, as verify_cert.py --leaves log builds them; None if contradictory"""
    lo, hi = mp['lo'], mp['hi']; units = []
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
                units.append(cvar[(i, j)] if want else -cvar[(i, j)]); continue
            if cst != want:
                return None
    return units


def load_run(cfg):
    d = cfg['dir']
    nv, root = vc.read_cnf(os.path.join(d, 'root.cnf'))
    nv2, cover = vc.read_cnf(os.path.join(d, 'cover.cnf'))
    assert nv2 <= nv, 'cover.cnf has variables root.cnf does not have'
    rs = set(root)
    extra = sorted(set(cl for cl in cover if cl not in rs))
    mp = json.load(open(os.path.join(d, 'root.map.json')))
    assert (mp['k'], mp['N'], mp['m']) == (cfg['k'], cfg['N'], cfg['m']), 'map is for another instance'
    cvar = {tuple(map(int, key.split(','))): var for key, var in mp['c'].items()}
    rec = {}
    for ln, line in enumerate(open(os.path.join(d, 'nodes.jsonl')), 1):
        if not line.strip():
            continue
        r = json.loads(line)
        if not (r['res'] in ('UNSAT', 'UNSAT_BOUNDS') and r.get('drat') == 'VERIFIED'):
            continue
        u = rec_units(r, mp, cvar)
        if u is None:
            continue
        cl = tuple(sorted(set(-x for x in u)))
        pair = 'lrat' if 'lrat' in (r.get('chk') or '') else 'drat'
        if cl not in rec:
            rec[cl] = (pair, float(r.get('secs', 0.0)), ln)
    lines = [l for l in open(os.path.join(d, 'root.cnf')) if l.strip() and l[0] not in 'pc']
    return {'cfg': cfg, 'nv': nv, 'nroot': len(lines), 'root_text': ''.join(lines), 'extra': extra, 'rec': rec,
            'ncover_root': len(cover) - len([c for c in cover if c not in rs])}


def key_of(run, cl):
    return run + ':' + hashlib.sha1(' '.join(map(str, cl)).encode()).hexdigest()[:16]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('config'); ap.add_argument('out')
    ap.add_argument('--procs', type=int, default=64); ap.add_argument('--floor', type=int, default=12)
    ap.add_argument('--tl1', type=int, default=7200); ap.add_argument('--tl2', type=int, default=14400)
    ap.add_argument('--heavy', type=float, default=600.0); ap.add_argument('--heavy-cap', type=int, default=24)
    ap.add_argument('--only', default=None); ap.add_argument('--limit', type=int, default=0, help='test: at most this many cubes per run')
    ap.add_argument('--seed', type=int, default=7)
    a = ap.parse_args()
    try:
        os.setsid()                      # own process group, so that SIGTERM can end the solvers with the driver
    except OSError:
        pass
    own_group = os.getpgrp() == os.getpid()

    def on_term(sig, frm):
        say('SIGTERM: ending the pass and its solvers')
        if own_group:
            os.killpg(os.getpgrp(), signal.SIGKILL)
        os._exit(143)
    signal.signal(signal.SIGTERM, on_term)

    os.makedirs(a.out, exist_ok=True)
    res_path = os.path.join(a.out, 'results.jsonl')
    cfgs = [c for c in json.load(open(a.config)) if a.only in (None, c['name'])]
    say(f"pass2 start on {socket.gethostname()}, pid {os.getpid()}, ceiling {a.procs}, tl1 {a.tl1}, tl2 {a.tl2}, heavy >= {a.heavy:.0f} s (at most {a.heavy_cap} at once)")
    say('verify_cert.py sha256', sha(os.path.join(HERE, 'verify_cert.py')), '| pass2.py sha256', sha(os.path.abspath(__file__)))
    for t in ('kissat', 'cadical', 'drat-trim', 'lrat-check'):
        say('tool', t, sha(os.path.join(vc.SOLV, t)))

    # what is already done
    done = {}
    if os.path.exists(res_path):
        for line in open(res_path):
            try:
                r = json.loads(line)
            except ValueError:
                continue                 # a line cut off by a stop
            done.setdefault(r['key'], []).append(r)

    runs = {}; heavy = []; light = []; retry = []; special = []
    for c in cfgs:
        R = load_run(c); runs[c['name']] = R
        for f in ('root.cnf', 'cover.cnf', 'root.map.json', 'nodes.jsonl'):
            say(f"input {c['name']}/{f} sha256 {sha(os.path.join(c['dir'], f))}")
        say(f"input {c['name']} caps {os.path.basename(c['caps'])} sha256 {sha(c['caps'])}")
        nomatch = [cl for cl in R['extra'] if cl not in R['rec']]
        say(f"run {c['name']}: k={c['k']} N={c['N']} m={c['m']}; root.cnf {R['nv']} variables, {R['nroot']} clauses; cover.cnf = {R['ncover_root']} clauses of root.cnf "
            f"+ {len(R['extra'])} extra clauses (cubes); {len(R['extra']) - len(nomatch)} cubes matched to a record, {len(nomatch)} not")
        for kind in ('audit', 'cover-lrat', 'cover-drat'):
            k_ = c['name'] + ':' + kind
            if not any(r['verdict'] in ('PASS', 'VERIFIED') for r in done.get(k_, [])):
                special.append({'run': c['name'], 'kind': kind, 'key': k_})
        todo = R['extra'] if not a.limit else random.Random(a.seed).sample(R['extra'], min(a.limit, len(R['extra'])))
        for cl in todo:
            k_ = key_of(c['name'], cl); prev = done.get(k_, [])
            rp, rs_, ln = R['rec'].get(cl, (None, 0.0, None))
            job = {'run': c['name'], 'kind': 'cube', 'key': k_, 'cl': cl, 'rec_pair': rp, 'rec_secs': rs_, 'rec_line': ln}
            if any(r['verdict'] == 'VERIFIED' for r in prev):
                continue
            if any(r['verdict'] in ('SAT', 'NOT_VERIFIED') for r in prev) or any(r['attempt'] == 2 for r in prev):
                continue                 # a problem or an open cube: reported, not tried again by itself
            if any(r['attempt'] == 1 for r in prev):
                job.update(pair=rp or 'lrat', tl=a.tl2, attempt=2); retry.append(job); continue
            job.update(pair=OTHER[rp] if rp else 'drat', tl=a.tl1, attempt=1)
            (heavy if rs_ >= a.heavy else light).append(job)
    heavy.sort(key=lambda j: -j['rec_secs'])
    random.Random(a.seed).shuffle(light)
    say(f"jobs: {len(special)} audit/cover, {len(light)} light cubes, {len(heavy)} heavy cubes, {len(retry)} second attempts; "
        f"already in results.jsonl: {sum(len(v) for v in done.values())} lines")

    tmpd = tempfile.mkdtemp(prefix='pass2_', dir=os.environ.get('TMPDIR'))
    lock = threading.Condition()
    st = {'target': a.procs, 'ceiling': a.procs, 'active': 0, 'heavy_active': 0, 'stop': False, 'n': 0, 'cpu': 0.0, 'bad': 0, 'ver': 0, 't0': time.time()}
    out = open(res_path, 'a')

    def write(r):
        out.write(json.dumps(r) + '\n'); out.flush(); os.fsync(out.fileno())

    def pick():
        if st['stop'] or os.path.exists(os.path.join(a.out, 'STOP')):
            st['stop'] = True; return None
        if special:
            return special.pop(0)
        if retry:
            return retry.pop(0)
        if heavy and (st['heavy_active'] < a.heavy_cap or not light):
            j = heavy.pop(0); j['heavy'] = True; return j
        if light:
            return light.pop()
        return None

    def run_job(j, tid):
        R = runs[j['run']]; c = R['cfg']
        if j['kind'] == 'audit':
            t0 = time.time()
            p = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'verify_cert.py'), c['dir'], str(c['k']), str(c['N']), str(c['m']), c['caps'], '--audit-only'],
                               capture_output=True, text=True)
            lines = p.stdout.strip().splitlines()
            ok = p.returncode == 0 and bool(lines) and lines[-1].startswith('PASS (audit only)')
            return {'verdict': 'PASS' if ok else 'FAIL', 'secs': time.time() - t0, 'text': lines[:1] + lines[-1:], 'pair': None, 'attempt': 1}
        if j['kind'].startswith('cover-'):
            pair = j['kind'][6:]
            v, secs = vc.prove(os.path.join(c['dir'], 'cover.cnf'), pair, a.tl2)
            return {'verdict': v, 'secs': secs, 'pair': pair, 'attempt': 1}
        st_n = j['key'].split(':')[1]
        path = os.path.join(tmpd, f'leaf_{tid}_{st_n}.cnf')
        with open(path, 'w') as f:
            f.write(f"p cnf {R['nv']} {R['nroot'] + len(j['cl'])}\n"); f.write(R['root_text'])
            f.write(''.join(f'{-l} 0\n' for l in j['cl']))
        v, secs = vc.prove(path, j['pair'], j['tl'])
        os.unlink(path)
        return {'verdict': v, 'secs': secs, 'pair': j['pair'], 'attempt': j['attempt'], 'tl': j['tl'], 'cl': list(j['cl']),
                'rec_pair': j['rec_pair'], 'rec_secs': j['rec_secs'], 'rec_line': j['rec_line']}

    def worker(tid):
        while True:
            with lock:
                while True:
                    j = pick() if st['active'] < st['target'] else None
                    if j is not None:
                        break
                    if st['stop'] or (not (special or retry or heavy or light) and st['active'] == 0):
                        lock.notify_all(); return
                    lock.wait(5)
                st['active'] += 1
                if j.get('heavy'):
                    st['heavy_active'] += 1
            try:
                r = run_job(j, tid)
            except Exception as e:           # a job that could not be run is reported, never counted
                r = {'verdict': 'ERROR', 'secs': 0.0, 'pair': j.get('pair'), 'attempt': j.get('attempt', 1), 'text': repr(e)}
            r.update(t=now(), run=j['run'], kind=j['kind'], key=j['key'])
            with lock:
                st['active'] -= 1
                if j.get('heavy'):
                    st['heavy_active'] -= 1
                write(r)
                st['n'] += 1; st['cpu'] += r['secs']
                if r['verdict'] in ('VERIFIED', 'PASS'):
                    st['ver'] += 1
                elif j['kind'] == 'cube' and r['verdict'] == 'UNKNOWN' and j['attempt'] == 1:
                    j2 = dict(j); j2.pop('heavy', None); j2.update(pair=j['rec_pair'] or 'lrat', tl=a.tl2, attempt=2); retry.append(j2)
                    say(f"no answer in {j['tl']} s with {j['pair']} for {j['key']} (record: {j['rec_pair']}, {j['rec_secs']:.0f} s): second attempt queued")
                else:
                    st['bad'] += 1
                    say('PROBLEM:', r['verdict'], j['key'], j['kind'], 'pair', r.get('pair'), 'attempt', r.get('attempt'))
                lock.notify_all()

    def cpu_stat():
        try:
            d = dict(l.split() for l in open(f'/sys/fs/cgroup/user.slice/user-{os.getuid()}.slice/cpu.stat'))
            return int(d.get('nr_periods', 0)), int(d.get('nr_throttled', 0))
        except OSError:
            return None

    def mem_avail_gb():
        for l in open('/proc/meminfo'):
            if l.startswith('MemAvailable'):
                return int(l.split()[1]) / 1048576
        return 1e9

    def governor():
        last = cpu_stat(); quiet = 0; tick = 0
        while True:
            time.sleep(30); tick += 1
            with lock:
                try:
                    st['ceiling'] = max(1, int(open(os.path.join(a.out, 'procs')).read().split()[0]))
                except (OSError, ValueError, IndexError):
                    pass
                cur = cpu_stat(); frac = 0.0
                if cur and last and cur[0] > last[0]:
                    frac = (cur[1] - last[1]) / (cur[0] - last[0])
                last = cur; mem = mem_avail_gb(); old = st['target']
                if mem < 80:
                    st['target'] = max(4, st['target'] - 16); quiet = 0
                elif frac > 0.10:
                    st['target'] = max(a.floor, st['target'] - 8); quiet = 0
                elif frac < 0.01:
                    quiet += 1
                    if quiet >= 4:
                        st['target'] += 4; quiet = 0
                else:
                    quiet = 0
                st['target'] = min(st['target'], st['ceiling'])
                if st['target'] != old:
                    say(f"jobs at once {old} -> {st['target']} (ceiling {st['ceiling']}, throttled {frac:.0%} of the periods, {mem:.0f} GB available)")
                left = len(special) + len(retry) + len(heavy) + len(light)
                s = {'t': now(), 'pid': os.getpid(), 'host': socket.gethostname(), 'target': st['target'], 'ceiling': st['ceiling'], 'active': st['active'],
                     'heavy_active': st['heavy_active'], 'left': left, 'left_light': len(light), 'left_heavy': len(heavy), 'left_retry': len(retry),
                     'finished_this_start': st['n'], 'verified_this_start': st['ver'], 'problems_this_start': st['bad'], 'job_seconds_this_start': round(st['cpu']),
                     'wall_seconds_this_start': round(time.time() - st['t0']), 'throttled': round(frac, 3), 'mem_available_gb': round(mem), 'stop': st['stop']}
                json.dump(s, open(os.path.join(a.out, 'status.json.tmp'), 'w')); os.replace(os.path.join(a.out, 'status.json.tmp'), os.path.join(a.out, 'status.json'))
                if tick % 20 == 0:
                    say(f"progress: {st['n']} jobs finished in this start ({st['ver']} verified, {st['bad']} problems), {left} left, {st['active']} running, "
                        f"{st['cpu'] / 3600:.1f} h of solver and checker time")
                lock.notify_all()

    threading.Thread(target=governor, daemon=True).start()
    ths = [threading.Thread(target=worker, args=(i,)) for i in range(max(a.procs, 128))]   # the `procs` file may raise the ceiling later
    for t in ths:
        t.start()
    for t in ths:
        t.join()
    out.close()
    try:
        os.rmdir(tmpd)
    except OSError:
        pass
    left = len(special) + len(retry) + len(heavy) + len(light)
    say(f"pass2 end: {st['n']} jobs finished in this start ({st['ver']} verified, {st['bad']} problems), {left} jobs left"
        + (' (stopped by the STOP file)' if st['stop'] else ''))
    if left == 0 and not a.limit and not a.only:
        open(os.path.join(a.out, 'DONE'), 'w').write(now() + '\n')
    sys.exit(0 if left == 0 and st['bad'] == 0 else 1)


if __name__ == '__main__':
    main()

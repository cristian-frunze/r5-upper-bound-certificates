#!/usr/bin/env python3
"""Cross-check of a finished second solve against the certificates themselves, without the driver's bookkeeping.

usage: crosscheck.py RUNS.json RESULTS.jsonl [--base DIR]

It shares no code with pass2.py, verify_cert.py or summary.py. For every run it reads root.cnf and cover.cnf with its
own parser and takes the extra clauses (clauses of cover.cnf that are not clauses of root.cnf). Then, from
results.jsonl alone:
  1. every extra clause has a record of kind "cube" with verdict VERIFIED whose literals are exactly that clause;
  2. that record's pair is the opposite of the pair of the first solve, and the pair of the first solve is read here
     from the line of nodes.jsonl the record points to ("chk" names lrat-check -> lrat, else drat), not from the record;
  3. no record of the run has a verdict other than VERIFIED, and no cube record is about a clause that is not extra;
  4. the run has an audit record PASS and cover records VERIFIED for both pairs.
It does not run a solver: that a VERIFIED record came from a checked proof is the driver's claim.
Exit code 0 iff every run passes every point."""
import json, os, sys


def clauses(path):
    out = []
    for line in open(path):
        if not line.strip() or line[0] in 'pc':
            continue
        t = [int(x) for x in line.split()]
        if t[-1] != 0:
            raise SystemExit(f'{path}: clause line without final 0')
        out.append(tuple(sorted(set(t[:-1]))))
    return out


def main():
    runs = json.load(open(sys.argv[1])); res_path = sys.argv[2]
    base = sys.argv[sys.argv.index('--base') + 1] if '--base' in sys.argv else None
    recs = [json.loads(l) for l in open(res_path) if l.strip()]
    print('results.jsonl:', len(recs), 'records')
    ok = True
    for c in runs:
        name = c['name']; d = os.path.join(base, name) if base else c['dir']
        root = set(clauses(os.path.join(d, 'root.cnf'))); cover = clauses(os.path.join(d, 'cover.cnf'))
        extra = [cl for cl in cover if cl not in root]; extra_set = set(extra)
        nodes = open(os.path.join(d, 'nodes.jsonl')).read().splitlines()
        mine = [r for r in recs if r['run'] == name]
        cubes = [r for r in mine if r['kind'] == 'cube']
        bad_verdict = [r for r in mine if r['verdict'] not in ('VERIFIED', 'PASS')]
        by = {}
        for r in cubes:
            if r['verdict'] == 'VERIFIED':
                by.setdefault(tuple(sorted(r['cl'])), []).append(r)
        missing = [cl for cl in extra_set if cl not in by]
        foreign = [cl for cl in by if cl not in extra_set]
        same_pair = 0; pair_mismatch = 0; counts = {'lrat': 0, 'drat': 0}
        for cl in extra_set:
            for r in by.get(cl, [])[:1]:
                node = json.loads(nodes[r['rec_line'] - 1])   # the driver numbers lines from 1
                first = 'lrat' if 'lrat' in (node.get('chk') or '') else 'drat'
                if node.get('res') not in ('UNSAT', 'UNSAT_BOUNDS'): pair_mismatch += 1
                if first != r['rec_pair']: pair_mismatch += 1
                if r['pair'] == first: same_pair += 1
                counts[r['pair']] += 1
        special = {r['kind']: r['verdict'] for r in mine if r['kind'] != 'cube'}
        good = (not missing and not foreign and not bad_verdict and same_pair == 0 and pair_mismatch == 0 and len(extra) == len(extra_set)
                and special.get('audit') == 'PASS' and special.get('cover-lrat') == 'VERIFIED' and special.get('cover-drat') == 'VERIFIED')
        ok = ok and good
        print(f"{name}: root.cnf {len(root)} distinct clauses, cover.cnf {len(cover)} clauses, extra {len(extra)} (distinct {len(extra_set)}); "
              f"cube records {len(cubes)}; extra clauses with a VERIFIED record {len(extra_set) - len(missing)}, without {len(missing)}; "
              f"records about a clause that is not extra {len(foreign)}; records with another verdict {len(bad_verdict)}; "
              f"proved with the first solve's own pair {same_pair}; first-solve pair or record line not as recorded {pair_mismatch}; "
              f"second solve by drat {counts['drat']}, by lrat {counts['lrat']}; audit {special.get('audit')}, cover-lrat {special.get('cover-lrat')}, "
              f"cover-drat {special.get('cover-drat')} -> {'PASS' if good else 'FAIL'}")
    print('CROSS-CHECK PASS' if ok else 'CROSS-CHECK FAIL')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

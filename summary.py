#!/usr/bin/env python3
"""Summary of a second pass: reads OUT/results.jsonl and OUT/log.txt (for the number of cubes per run).
usage: summary.py OUT [--md]      Exit code 0 iff every run is complete with no problem."""
import collections, json, os, re, sys
out = sys.argv[1]; md = '--md' in sys.argv
total = {}
for line in open(os.path.join(out, 'log.txt')):
    m = re.search(r' run (\S+): .*\+ (\d+) extra clauses', line)
    if m:
        total[m.group(1)] = int(m.group(2))
by = collections.defaultdict(lambda: collections.defaultdict(list)); special = collections.defaultdict(dict); t0 = t1 = None; nlines = 0
for line in open(os.path.join(out, 'results.jsonl')):
    try:
        r = json.loads(line)
    except ValueError:
        continue
    nlines += 1; t0 = min(t0 or r['t'], r['t']); t1 = max(t1 or r['t'], r['t'])
    if r['kind'] == 'cube':
        by[r['run']][r['key']].append(r)
    else:
        special[r['run']][r['kind']] = r['verdict']
ok = True; rows = []
for run in sorted(total):
    c = collections.Counter(); secs = 0.0; pairs = collections.Counter()
    for key, rs in by[run].items():
        secs += sum(x['secs'] for x in rs)
        good = [x for x in rs if x['verdict'] == 'VERIFIED']
        if good:
            x = good[0]; c['other pair' if x['pair'] != x['rec_pair'] else "record's pair"] += 1; pairs[x['pair']] += 1
        elif any(x['verdict'] in ('SAT', 'NOT_VERIFIED', 'ERROR') for x in rs):
            c['problem'] += 1
        elif any(x['attempt'] == 2 for x in rs):
            c['open'] += 1
        else:
            c['second attempt waiting'] += 1
    done = c['other pair'] + c["record's pair"]; sp = special[run]
    complete = done == total[run] and sp.get('audit') == 'PASS' and sp.get('cover-lrat') == 'VERIFIED' and sp.get('cover-drat') == 'VERIFIED'
    ok &= complete and not c['problem'] and not c['open']
    rows.append((run, total[run], done, c['other pair'], c["record's pair"], c['open'] + c['second attempt waiting'], c['problem'], sp.get('audit', '-'), sp.get('cover-lrat', '-'),
                 sp.get('cover-drat', '-'), secs / 3600, pairs['drat'], pairs['lrat']))
head = ('run', 'cubes', 'proved again', 'with the other pair', "with the record's pair", 'no answer yet', 'problems', 'audit', 'cover (lrat)', 'cover (drat)', 'CPU-hours',
        'by kissat + drat-trim', 'by CaDiCaL + lrat-check')
if md:
    print('| ' + ' | '.join(head) + ' |'); print('|' + ' --- |' * len(head))
    for r in rows:
        print('| ' + ' | '.join(f'{x:.1f}' if isinstance(x, float) else f'{x:,}' if isinstance(x, int) else str(x) for x in r) + ' |')
else:
    for r in rows:
        print('; '.join(f'{h}: {x:.1f}' if isinstance(x, float) else f'{h}: {x}' for h, x in zip(head, r)))
print(f"results.jsonl: {nlines} lines, first {t0}, last {t1}; DONE file: {'yes' if os.path.exists(os.path.join(out, 'DONE')) else 'no'}")
print('SECOND PASS COMPLETE, NO PROBLEM' if ok else 'second pass not complete (or a problem is listed above)')
sys.exit(0 if ok else 1)

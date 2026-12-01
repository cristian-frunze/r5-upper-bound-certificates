# Upper bounds for r_5(117), r_5(119) and r_5(121): checkable SAT certificates

r_5(n) is the size of the largest subset of {1, ..., n} with no 5-term arithmetic progression (OEIS [A003004](https://oeis.org/A003004)). This repository holds a certificate for each of three upper bounds:

| Claim | Run folder | Cap table | Cases |
| --- | --- | --- | --- |
| r_5(117) <= 68 | `runs/r5_117_69` | `caps/caps_k5.txt` | 9,038 |
| r_5(119) <= 69 | `runs/r5_119_70` | `caps/k5_c117.txt` | 6,249 |
| r_5(121) <= 70 | `runs/r5_121_71` | `caps/k5_c120.txt` | 13,616 |

With sets of 68, 69 and 70 elements that have no 5-term progression, the bounds give r_5(116) = r_5(117) = 68, r_5(118) = r_5(119) = 69 and r_5(120) = r_5(121) = 70. The sets are not in this repository. A set is checked in a few lines of code.

## What the proofs assume

- **The earlier terms.** The values r_5(n) for n <= 115 from the b-file of A003004 are used as upper bounds ("caps") on the number of elements in every window of fewer than N consecutive integers. They are taken from the literature and are not proved here.
- **A chain.** The proof for 119 uses r_5(117) <= 68, and the proof for 121 uses r_5(119) <= 69. Both enter through the cap tables. If the first bound were wrong, the other two would lose their proof.
- **The checkers.** No SAT solver is trusted: every refutation comes with a proof that a proof checker accepts. What is trusted is the two checkers (`drat-trim` and `lrat-check`, neither of them a formally verified program), the Python verifier `verify_cert.py` with its clause audit, and Python itself.

## How a certificate works

`verify_cert.py` explains this in full at its top. In short, for a claim r_5(N) <= m - 1:

1. `root.cnf` is a SAT formula that says "a set with no 5-term progression and exactly m elements exists in {1, ..., N}, and every shorter window respects the caps". The verifier checks every clause of it on its own (the audit): each one is a progression clause, a consequence of the counting facts, or a symmetry clause that holds for the set or its mirror image. So if `root.cnf` has no solution, no such set exists.
2. `cover.cnf` holds clauses of `root.cnf` plus one extra clause per case. It is refuted with a checked proof, so the cases cover everything.
3. For every extra clause C, `root.cnf` together with the negation of C is refuted with a checked proof. So `root.cnf` implies every extra clause, and with step 2 `root.cnf` has no solution.

`nodes.jsonl` is the record of the first solve (the search tree and which solver closed which case). The verifier needs it only in its default mode `--leaves log`, which trusts the verdicts logged during the first solve. `--leaves all` trusts none of them and proves every case again.

## Files

| Path | What it is |
| --- | --- |
| `runs/<run>/root.cnf`, `cover.cnf` | the two formulas of the certificate (DIMACS) |
| `runs/<run>/root.map.json` | which variable stands for what; the audit does not trust it |
| `runs/<run>/nodes.jsonl` | record of the first solve |
| `caps/` | the three cap tables |
| `verify_cert.py` | standalone verifier (Python standard library only) |
| `pass2.py`, `runs.json` | driver that proves every case of all three runs again; resumable |
| `summary.py` | prints the table below from the driver's output |
| `crosscheck.py` | checks `second-solve/results.jsonl` against the formulas without the driver's bookkeeping: every case has its record, proved with the other pair |
| `second-solve/results.jsonl` | one line per job of the second solve |
| `second-solve/log.txt` | its log, with the sha256 of every input and tool. The machine's name is replaced by `<host>`; nothing else is changed |
| `SHA256SUMS` | sha256 of every file here |

## Check it yourself

You need Python 3 and four programs, as executables in a folder `solvers/` next to `verify_cert.py`:

| Program | Repository | Commit used |
| --- | --- | --- |
| `kissat` | https://github.com/arminbiere/kissat | `8af8e56f174b778aef3aa45af9f739b2a5f492c2` |
| `cadical` | https://github.com/arminbiere/cadical | `e4d9bd93af444c6575a908a24da2c4130cb2a1c7` |
| `drat-trim` | https://github.com/marijnheule/drat-trim | `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` |
| `lrat-check` | the same checkout (`lrat-check.c`) | `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` |

Build each one the way its repository describes.

```bash
# The audit alone: seconds, and needs no solver.
python3 verify_cert.py runs/r5_117_69 5 117 69 caps/caps_k5.txt --audit-only

# Audit, cover, and a random sample of 200 cases proved again.
python3 verify_cert.py runs/r5_117_69 5 117 69 caps/caps_k5.txt --leaves 200 --pair drat --procs 8

# Everything, every case proved again with one solver and checker pair (lrat or drat).
python3 verify_cert.py runs/r5_117_69 5 117 69 caps/caps_k5.txt --leaves all --pair lrat --procs 32
python3 verify_cert.py runs/r5_119_70 5 119 70 caps/k5_c117.txt --leaves all --pair lrat --procs 32
python3 verify_cert.py runs/r5_121_71 5 121 71 caps/k5_c120.txt --leaves all --pair lrat --procs 32

# Or the whole second solve as it was run here, then its table.
python3 pass2.py runs.json out --procs 32
python3 summary.py out

# Check the published results of the second solve against the formulas (no solver needed).
python3 crosscheck.py runs.json second-solve/results.jsonl
```

Each command exits with code 0 only when every step passed. Proving every case again is a large job: see the CPU-hours below.

## The second solve

In the first solve each case was closed by one of two pairs: kissat with drat-trim, or CaDiCaL with lrat-check. The second solve proved every case again with the pair it was **not** closed with the first time, and proved each cover formula with both pairs.

**Result: every case of the three certificates was proved again, with no problem.** The three clause audits passed and the six cover proofs were accepted.

| run | cubes | proved again | with the other pair | with the record's pair | no answer yet | problems | audit | cover (lrat) | cover (drat) | CPU-hours | by kissat + drat-trim | by CaDiCaL + lrat-check |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| r5_117_69 | 9,038 | 9,038 | 9,038 | 0 | 0 | 0 | PASS | VERIFIED | VERIFIED | 284.4 | 8,102 | 936 |
| r5_119_70 | 6,249 | 6,249 | 6,249 | 0 | 0 | 0 | PASS | VERIFIED | VERIFIED | 370.7 | 4,906 | 1,343 |
| r5_121_71 | 13,616 | 13,616 | 13,616 | 0 | 0 | 0 | PASS | VERIFIED | VERIFIED | 594.5 | 12,044 | 1,572 |

results.jsonl: 28912 lines, first 2026-11-30T09:53:29Z, last 2026-12-01T05:57:29Z; it ran to its end

SECOND PASS COMPLETE, NO PROBLEM

## How this was made

The formulas, the verifier and the driver were written, and the computations run, by AI agents (Anthropic's Claude) working for the owner of this repository, between 28 November and 1 December 2026. That is the reason the certificates are published in full: they are meant to be checked, not believed.

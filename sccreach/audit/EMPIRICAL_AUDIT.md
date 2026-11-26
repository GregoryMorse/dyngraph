# Empirical audit (R08)

Evidence level: computational for the table checks, audit for the rest. Tool: `ref/empirical_audit.py` (output `evidence/R08/empirical_audit.json`). No timing was re-run.

## Verdicts

| Claim | Verdict | Finding | Erratum |
|---|---|---|---|
| EXP-1 | consistent | nuutilaReachSCC in sccreach.py is iterative (explicit stack of (v, w, iterator) triples, no recursion) and handles self-loops (is_self_loop). Hardware and 'carefully optimized' are not checkable. | - |
| EXP-2 | imprecise | The repository contains sccreach.py, graph.py and test.py (test.scc_timing calls timing_dyn_scc_reach in the later test.py; at the ICAI2026 tag the call is commented out). As committed, experiment 2 cannot run: get_real_cfgs returns a list of edge lists and timing_dyn_scc_reach does results[c] with c such a list (TypeError: unhashable type 'list', demonstrated). Experiments 0 and 1 are runnable. See E27. | E27 |
| EXP-3 | imprecise | The paper's counts equal the number of .gdl files per directory, which includes calls.gdl: sendmail 1599 files / 1598 func_ files, smbd 799/798, vsftpd 705/704, explorer.exe 11703/11702, kernel32.dll 2533/2532, user32.dll 2651/2650. The function counts are one less. See E26. | E26 |
| EXP-4 | verified | Embedded tables: Inc < COL and Dec < COL in 316/316, 20/20, 20/20 rows (real, random, locality); Dec > Inc on every row of all three tables. 'Inc slower than single offline' holds on all rows except n = 2..5 of the real-CFG table (E24). | E24 |
| EXP-5 | verified-qualified | Inc/OL ratio: real CFGs [0.43, 92.46] (log-log slope vs n 0.459), random [8.42, 15.99] (slope 0.195), locality [16.81, 107.23] (slope 0.66). 'About a constant' holds only roughly for the random graphs; Dec/OL grows with slope 1.481 (random), 0.806 (locality), 0.674 (real), consistent with 'roughly a2 n'. Timing data are not reproducible exactly; no rerun was made. | - |
| APC-1 | verified | graph.random_digraph draws source from the set of vertices already reached (starting with 1) and rejects pairs already in edgeset, so the n^2/2 edges are distinct and connectivity is maintained; self-loops are allowed (457 of 466 sampled graphs contain one). 466 sample graphs: all have floor(n^2/2) distinct edges and a non-trivial SCC. The reverse-order deletion is performed in graph.timing_test (not re-read here beyond the signature). | E25 |
| IMP-3 | consistent | Same as EXP-2: the repository exists with the named files. | E27 |
| EXP-7 | not-verifiable | A qualitative reading of the tables: Dec/OL is largest for the random graphs (up to about 1690x) which have many large components, and smaller for locality graphs; consistent but an interpretation. No rerun. | - |
| EXP-8 | consistent | cfgs/ holds GDL files with calls.gdl and func_*.gdl in unsanitized and *_sanitized directories for the six programs; get_real_cfgs reads the unsanitized directories. IDA export itself is not checked. | E26 |

## Embedded tables

| Table | rows | Inc<COL | Dec<COL | Dec>Inc | Inc>OL | rows with Inc not > OL |
|---|---|---|---|---|---|---|
| data3 (real CFGs) | 316 | 316 | 316 | 316 | 312 | [2, 3, 4, 5] |
| data (random) | 20 | 20 | 20 | 20 | 20 | - |
| data2 (locality) | 20 | 20 | 20 | 20 | 20 | - |

## Corpus counts

| Directory | .gdl files | func_ files | graphs with >= 1 edge loaded |
|---|---|---|---|
| sendmail | 1599 | 1598 | 940 |
| smbd | 799 | 798 | 286 |
| vsftpd | 705 | 704 | 442 |
| explorer.exe | 11703 | 11702 | 10709 |
| explorer.exe_sanitized | 11703 | 11702 | 10709 |
| kernel32.dll | 2533 | 2532 | 1671 |
| kernel32.dll_sanitized | 2533 | 2532 | 1671 |
| user32.dll | 2651 | 2650 | 1997 |
| user32.dll_sanitized | 2651 | 2650 | 1997 |

The fraction of graphs loaded is much lower than the file count (single-block functions have no edges); the paper's plots (316 sizes) are per size bucket and are not tied to these counts here.

## Errata decisions

- **E24** confirmed-computational (n = 2..5 of data3.csv).
- **E25** confirmed-audit: distinctness is enforced by the generator but unstated; the self-loop remark added.
- **E26** new, confirmed-audit: counts include calls.gdl.
- **E27** new, confirmed-audit: the committed harness fails in experiment 2 (artifact note).

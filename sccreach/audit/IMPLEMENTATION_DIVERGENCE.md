# Released implementation versus the printed algorithms (R04)

Evidence level: audit (code reading) plus Python differential testing. Source: `source/implementation/sccreach.py`
and `graph.py` (commit f5efb494, hashed in `source/SOURCES.json`). Per the fidelity policy in `AGENTS.md`, the
code is the ground truth for what the authors intended; it is audited, not assumed correct.

**Baseline (added 2026-10-13).** The reference for an implementation erratum is the `ICAI2026` release tag (commit
1f1ddfb2, 2026-04-13); a defect introduced later is a later bug, not an erratum. `sccreach.py` here is byte-identical to the tag
(SHA-256 791b17e4...). `graph.py` here is a later version; its `DisjointSet` class is textually identical to the tag's, and the
differences lie in `PartitionRefinement` (one line), a backslash escape, the OEIS verification routines, the CFG sanitiser and
two `edge_condition` guards in the benchmark drivers, none of which is used by any divergence or erratum below. The tag copies are
kept as `source/implementation/graph_ICAI2026.py` and `test_ICAI2026.py`. Result: every implementation erratum already holds at the
tag; none is a later bug. One wording fix: at the tag `test.scc_timing` has the call to `timing_dyn_scc_reach` commented out
(E27 / EXP-2).

## Differential results (`ref/differential.py`, `evidence/R04/report.json`)

| Subject | Test | Result |
|---|---|---|
| Model, corrected algorithms (`fixed`) | all 65,536 digraphs on 4 vertices (and all smaller) with self-loops x every edge toggle x 5 choice strategies; 100,000 random updates up to n = 8 | 0 failures |
| Model, printed Algorithm 1 | same sets, 5 strategies | 0 failures (E04 concerns visit counts only) |
| Model, printed Algorithm 2 | same sets | stuck at line 13 on all 147,800 splitting deletions at n <= 4; never stuck elsewhere; never wrong when it does not get stuck (every outcome classified) |
| Model, `min` and `seednew` repairs | n <= 3 exhaustive | `min` wrong on 48 of 728 splits, `seednew` wrong on 630 of 728 (E02, E03) |
| Released `do_inc_reach_scc`, `do_dec_reach_scc` | 526,625 exhaustive insertions and 526,625 deletions (n <= 4) and 100,000 random updates (n <= 8) | 0 failures, 0 exceptions |
| Released `do_inc_batch_reach_scc` (both `fullrebuild`), `do_dec_batch_reach_scc` | 25,006 random batches of 1-5 edges (n <= 8) | 0 failures, 0 exceptions |

Setup: the tested functions were run from a temporary copy with stub `cfg`/`dfs` modules (imported at the top of
`sccreach.py`, used only by the benchmark drivers); the repository copies were not touched. States were built from
`nuutila_reach_scc` and `DisjointSet.union(..., True)`. Result: no implementation failure, so no new erratum from
this round. Tests of this size are evidence of correctness at small size, not a proof; the optional X rounds would
port the implementation to Lean.

## Divergences (all confirmed by reading the code)

| # | Printed (page 94-95) | Released code | Consequence |
|---|---|---|---|
| D1 | Alg. 1 line 17: visited test `z notin V` compares a vertex with a set of roots | `do_inc_reach_scc`: `visited` holds roots and tests `z` after `find` | the code has the root-based test (the fix of E04) |
| D2 | Alg. 1 line 16: `reach[v] <- reach[v] U R` for every ancestor | pushes only `r = ({ycomp} U reach[ycomp]) - reach[xcomp]` and stops at an ancestor with `ycomp in reach[v]` | pruning; fewer visits, same result in all tests |
| D3 | Alg. 1 lines 7-12: scan `find(z)` for `z in reach[yc] U {yc}` | scans `reach[ycomp]` after adding `ycomp`, filtering `comp in sccs` | same set of merged components |
| D4 | Alg. 2 line 7-8: run `nuutilaReachSCC` on the SCC and compare `\|subscc\| = 1` | `check_reach(y)`: a backward search from `y` inside the SCC looking for `x`; Nuutila only if it fails | the text of Section 4 (O(m+n) DFS check) describes this; the printed algorithm does not have it (E12) |
| D5 | Alg. 2 lines 11-17: rebuild sub-components sink-first from `subreach` and external successors | `reach[v] = rs | subreach[v]` for every new component, where `rs` is the old external reach | over-approximation, repaired afterwards |
| D6 | Alg. 2 lines 19-25: selection of `v` by `(reach[w] \ {w}) cap P = {}`, then `reach[v] \ (R \ U)` | no selection rule: collects the affected ancestors (`visited`), builds `reachFrom[z]` (affected ancestors that still reach `z`) by memoized backward search, and removes `sccs[z]` from `reach[v]` when `v` is not in `reachFrom[z]` | the O(n^2) union/subtraction counts of Section 4 refer to this (E12, E05) |
| D7 | split case propagates nothing (E02) | the same `reachFrom` pass runs for the split case, over predecessors of the new components | the implementation does propagate after a split |
| D8 | `lp.union(a, b)` by argument order, `lp.unmerge(S)` | `DisjointSet.union(a, b, ordered=True)` links `b` under `a` with path compression only; `unmerge` resets `parent` but not `rank` | E07 |
| D9 | self-loop removal `reach[x] \ {y}` | `reach[x].remove(y)` (KeyError if absent; present whenever the edge existed) | same |
| D11 | Nuutila's algorithm: successors of a component are merged once, sorted by index (set work `closureCost`) | `nuutila_reach_scc`: the `for x in sorted(l, ...)` loop is inside the `while len(sc) != stackheight[v]` loop, so after every pop the accumulated list is re-sorted and re-tested (`if not x in reach[v]`) | with `r` distinct successor components the tests number `r(r+1)/2` and the sorts cost `sum j log j` (`Nuutila.mergeLoopC_quadratic`); results and the number of set unions are unchanged, so every correctness theorem stands, but the released deletion exceeds the paper's `O(nm+n^2)` by up to a logarithmic factor on hubs with many sink components. Moving the loop out of the `while` removes it. **Fixed in the repository `sccreach.py` (X18, erratum E29; the tag copy under `source/implementation/` is unchanged)**: the one-line dedent gives identical `sccs`/`reach` on 19094 instances (`evidence/X18/fix_check.py`), `Nuutila.mergeLoop_eq_mergeFix` proves the two loops equal, and `Nuutila.nuutila_work_le` bounds the repaired machine by `3n + (3n+2)m` |
| D12 | `do_inc_batch_reach_scc` (Appendix B, second incremental method): edges tested against the reachability of the graph before the batch (`edgescomp`), components merged pairwise | the batch is the single-pair update `do_inc_reach_scc` on a real edge when one cross-component pair remains, otherwise Nuutila on the condensation of all pairs `(find x, find y)` | the released pre-merge loop misses cycles closed through other batch edges (E28, counterexamples A and B) and its merge loop does a redundant cubic `reach[v] \|= reach[z]`. **Fixed in the repository `sccreach.py` (X19; the tag copy is unchanged)**: `edgescomp` removed, every cross edge goes to `edgesprop` as `(find x, find y)`, `reach[z]` union dropped; 117440 differential instances with 0 failures (`evidence/X19/inc_batch_fix_check.py`); Lean: `IncRunB.correct`, `IncRunBC.cost_le` |
| D10 | Appendix B batching | `do_dec_batch_reach_scc` rebuilds every touched SCC with Nuutila (the intact check `check_reach` is defined but its call is commented out) | batch deletion does not use the check described in Appendix B |

Side observation (not an erratum of the paper): the helper `check_scc` in `sccreach.py` calls `verify_reach_sccs`
and discards its result, so it cannot fail; the driver `verify_dyn_scc_reach` uses the comparer instead.

## What this means for the formalization

- E12 and E13 are confirmed by the table above (`confirmed-audit`).
- The Lean development keeps the printed algorithms literal (R19, R23), proves the corrections that keep the printed
  structure (R22, R26), and treats D1-D10 as the intended design: where a correction has a choice, it follows the code
  (root-based visited test, intact check before Nuutila, root array or union by rank for E07).
- Optional round X01 would verify the released code itself.

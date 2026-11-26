# Corrected ordinary-BFS new-head insertion

The actual `bfs/bfs_inc.py:do_inc_add_edge_nolex` raised `KeyError(2)` on the
graph with isolated vertices 1,2 after inserting 1→2: the old expression read
`level[y]` when newly reachable y had no level. The original source and exact
failure are preserved in `R15_new_head_before_bfs_inc.py` and
`R15_new_head_before.json`.

The corrected procedure assigns `lvl = level[x] + 1`, matching the already
corrected Appendix A.1. For an old head that passes the guard, its old level
is at least `level[x]+1`, so the corrected value equals the old expression's
value wherever that old expression was defined. The provenance comments now
disclose the correction. Historical top-level `bfs.py` remains preserved.

Six targeted cases and all 24,772 absent-edge insertions on loopless graphs
through n=4 pass independent checks of reachability, shortest distances,
earliest parents, BFS three-point, inverse numbering and complete level-end
boundaries. These start from one canonical ordinary BFS state per graph; they
do not exhaust all valid old orders, mixed histories or larger graphs.

The first after-check used certificate initialization, whose boundary list
omits the trailing end expected by the ordinary routine. That test adapter
failed with `IndexError`; it is preserved as
`R15_new_head_test_adapter_v1.py`. The corrected adapter constructs an ordinary
BFS state with every level end and independently checks each prestate.
`R15_initialization_adapter_review.json` records the actual differing boundary
lists. This adapter error is not counted as an additional implementation defect.

This is a tested code repair, not a Lean proof of the ordinary procedure.
`BFS:revised:level_access`, initialization, all repair branches and mixed
histories remain formally open. `R15_new_head_after.json` and its guarded
memory receipt record the empirical scope precisely.

The implementation hash changed. All existing runtime tables are therefore
stale for this source and must be regenerated. A fresh complete campaign is
running in `/home/morse/codex-bfs-runtime-20261027-01` on the authorized`.111`
server, under 8 GB/no swap with source-checked per-worker progress. Its Python
and host differ from the previous Windows campaign, so their timings cannot
establish a matched before/after speed improvement. All five table bodies and
the manuscript's numerical interpretation require final reconciliation.

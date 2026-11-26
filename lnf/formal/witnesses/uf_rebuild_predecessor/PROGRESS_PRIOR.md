# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn257; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceUfRebuild_dfsStorage derives maintained backend storage, including tree field registry, child-cell registry, timestamp storage, successor graph registry and liveness, through the actual first UF rebuild statement, plus retained self private ownership. Native private-role separation protects backend fields; dictionary/set type separation protects graph registry without token exclusions.

Exact domain: Only BEFORE StorageLive, GraphCellRegistry for the actual DFS successor graph, self private ownership (any token) and actual SourceUfRebuildDfsRun. Seed/traversal/return allocations derive backend storage; actual three result writes preserve it. No AFTER storage/frame/read/ownership premise, heap retagging or SourceOuterMemory input. Predecessor registry transport is still open.

Acceptance met for maintained backend/successor storage and caller ownership through actual first rebuild statement. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. One Lean root registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary 7e34291009f9 verified 1512 sources/10001 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceUfRebuild_predecessorRegistry: transport an ordinary BEFORE predecessor GraphCellRegistry through actual root-list/setup/seed/DFS/return/result writes, using native dictionary/set and owned-role mutation lemmas; then bind all actual _full_uf_sweep inputs/results. Compose initializer ownership and chronological fixed-vertex history; rebuild counters, scratch/forest/DSU layout and other rejection paths remain. Jungle/clock/current semantic-node correspondence open. Recursive source binding pending preserved 256MiB failure; finite rebuild leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.

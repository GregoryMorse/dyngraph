# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn256; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceUfRebuild_dfsResultFields derives the three exact caller DFS result fields from the actual DFS return allocation witness, native triple unpack and ordered assignments. sourceUfRebuild_dfsInputFields preserves root/succ/pred reads through the same actual root-list/DFS/assignment run, using BEFORE liveness, registry and private ownership. New finite binding checks the original/prepared first _rebuild statement and marks its sweep/counter suffix open.

Exact domain: Result fields require only actual SourceUfRebuildDfsRun, with root/list/graph argument evaluation, actual setup/seed/while/return allocation, native triple unpack and writes. Input preservation adds only BEFORE StorageLive, GraphCellRegistry and self private ownership (any token). No arbitrary AFTER tuple, desired read/frame/storage, heap retagging or SourceOuterMemory premise.

Acceptance met for exact DFS result fields and preserved caller input reads through actual first rebuild statement. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary 29d0f51f1181 verified 1511 sources/9999 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceUfRebuild_dfsStorage: derive maintained backend storage and graph registries through the same result assignments from native ownership/type separation, then bind actual _full_uf_sweep inputs/results. Compose actual initializer ownership and legal fixed-vertex history; finish rebuild counters, scratch/forest/DSU layout and other rejection paths. Jungle/clock/current semantic-node correspondence remains open. Recursive source binding pending preserved 256MiB failure; finite rebuild leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.

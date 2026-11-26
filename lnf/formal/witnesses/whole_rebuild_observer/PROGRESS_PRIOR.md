# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn253; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceUfInitGraphPrefix_graphMemory derives both exact initialized root dictionary/set memories, their graph ownership roles, final StorageLive and succ/pred/rejected_ops reads through the actual initializer prefix. Native type separation frames every attribute write; allocation freshness/liveness preserves the first graph through construction of the second.

Exact domain: Only ordinary BEFORE StorageLive and actual SourceUfInitGraphPrefixRun: root/factor writes, empty-set/singleton-dictionary allocations for both graphs, pointer writes and chained zero counters. No original graph pointer, dictionary/set content, AFTER frame/ownership/read or SourceOuterMemory premise. Endpoint remains BEFORE trailing _rebuild(); original and prepared sources unchanged.

Acceptance met for complete exact initialized graph memories. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. One Lean root registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary fef35722b287 verified 1508 sources/9995 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceWholeRebuild_observerAttributeFrame: use actual SourceWholeRebuildRun setup allocations, fresh backend seed and sourceRebuildWhile_history to preserve the existing self attribute object; reuse maintainedHistory_observerAttributeFrame, with no taggedNativeGraph retagging or AFTER frame premise. Then bind UF rebuild DFS/sweep/result/counter steps and chronological fixed-vertex history. Scratch/forest/DSU layout, other rejection paths and Jungle/clock/current node correspondence remain open. Recursive source binding pending preserved 256MiB failure; finite initializer leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.

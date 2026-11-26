# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn255; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceUfInitGraphPrefix_rebuildInputs derives the actual initializer root read, both exact graph memories/registries, liveness and graph/counter fields. sourceUfInitGraphPrefix_dfsObserver composes actual singleton root-list allocation and whole DFS rebuild, preserving the caller object/owner and root/succ/pred reads; ownership is derived through initializer actions from BEFORE ownership.

Exact domain: BEFORE StorageLive plus actual initializer prefix; second root additionally BEFORE self private ownership, actual singleton root-list allocation and actual SourceWholeRebuildRun. All private tokens allowed. No original root/graph read, initialized ownership, AFTER frame/read/storage, retagging or SourceOuterMemory premise. DFS result field assignment and UF sweep remain outside this endpoint.

Acceptance met for actual initializer root/graph inputs and their preservation through root-list allocation and whole DFS rebuild. Caller receiver/history binding and other rejection paths remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: one new module, all logs/SHA and exact cache counts retained. Two Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary 669d20c3b387 verified 1510 sources/9997 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceUfRebuild_dfsResultFields: bind actual dfs.do_dfs tuple result unpack and three self attribute assignments using existing SourceUfTupleUnpackRun and ufAttributeAssign_read/namedFieldFrame lemmas, preserving root/succ/pred inputs. Then bind actual _full_uf_sweep and rebuild counters, chronological fixed-vertex histories, scratch/forest/DSU layout and other rejection paths. Jungle/clock/current semantic-node correspondence remains open. Recursive source binding pending preserved 256MiB failure; unchanged finite initializer leaf does not discharge it. D1/D2, accepted repair/caller, totality, physical/cost and both papers incomplete; correction prepared/unapplied, general_restoration_proved=false.

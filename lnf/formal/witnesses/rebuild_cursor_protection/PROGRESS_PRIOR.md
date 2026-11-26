# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn59, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildScan_timeCases and sourceRebuildScan_nativeZeroRowOutcome: actual scan either exits at time+1 with every semantic successor visited, or performs an actual descent to an unvisited semantic child at unchanged time. No desired exit-time premise.

Closed sourceRebuildPreScan_nativeRowOutcome_tailVisited: actual native iterator and scan derive that dichotomy; complete finite tail preserves exited-row visitation. Closed sourceRebuildPrepare_freshTailVisited: fresh entry followed by actual scan/tail derives final entered-node visitation and retention of previous members.

Domain: actual finite scan/prepare/tail; BEFORE typed visited set. Native real-row outcome uses BEFORE GraphInputReads/zero cursor; iterator composition uses virtual label zero. Fresh-entry visitation also supports sorted mode. No AFTER membership/coverage/time premise, SourceOuterMemory or replay. Fixed-vertex scope. Global tree/interval coverage remains open.

Acceptance met for four-root necessary dependency batch. Lean4.35.0-rc3 first focused pass: 1 compiled/433 exact cache hits, no diagnostics. Logs/SHA archived witnesses/rebuild_row_outcome; recursive binding preserves predecessors.

Controller audit 9d479d629c4a healthy: 1167 sources/9082 roots. Queue refreshed from hash-matching immutable audited ledger. Four roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildDescend_privateCursor: derive suspended private11 parent-cursor protection through actual tree-node/edge/tuple pushes by ownership separation and maintained storage. Then stack-frontier invariant combines pending row suffixes, unentered child and visited nodes; use enumeration/exhaustion to prove sourceWholeRebuild_realRowCoverage.

Residual: global frontier/row coverage; Jungle/parent/clock correspondence; complete caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

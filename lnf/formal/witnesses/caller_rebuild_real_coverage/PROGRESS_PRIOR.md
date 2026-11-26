# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn86, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildWhile_rootDebtClosure: induction on actual finite native while carries unvisited root-label saved debts through pop/prepare/scan; executed empty-stack exit proves all root-list labels visited. Fresh preparation discharges entered label; resume exposes cursor suffix; actual scan debt conservation and row uniqueness bind recursive rows.

Closed sourceRebuildRootScan_rootDebtCoverage: actual root scan from owned native zero-index cursor derives all unvisited root-list debts without an assumed coverage premise. Closed sourceRebuildRootScanWhile_rootCoverage: composing that scan with actual while proves every root-list label visited.

Domain: BEFORE maintained storage/semantic graph reads, virtual label zero, private8 real-label root array, typed owned visited set, native pending stack with semantic rows, actual successor field; actual finite executions. While lemma requires BEFORE debts; root scan derives them from BEFORE typed private11 root cursor at zero. Fixed-vertex scope, no desired AFTER premise or SourceOuterMemory.

Acceptance met for root obligations and scan/while root visitation. Lean4.35.0-rc3 final focused pass: 1 compiled/459 exact cache hits. Four attempt logs/SHA preserved in witnesses/rebuild_while_root_debt; fixed import rename, done-state naming, Option.none shadowing and popped cursor inference. Recursive binding preserves predecessors.

Controller boundary ea81e0049529: 1194 sources/9159 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Three new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildSetupSeed_whileRootCoverage: destruct actual while first step; audited setup/seed first-pop theorem derives root label/None/empty stack/list. Actual fresh root preparation derives zero-index cursor; carry storage/graph/list/visited/semantic rows into scan/while theorem. Caller registration/seed enumeration then binds root-list membership to every in-scope real vertex.

Residual: initial setup/seed/caller binding and whole coverage; Jungle/parent/clock; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

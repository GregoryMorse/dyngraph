# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn65, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildPendingCursor_prepare: actual native fresh allocation derives private11 cursor ownership/two-slot contents; actual resume reuses BEFORE validity. Closed sourceRebuildPendingStack_prepare: actual preparation preserves stack contents/owner and every pending tuple/native cursor.

Closed sourceTreeAddNode_pendingStack and sourceTreeAddEdge_pendingStack: actual node allocation/writes and both edge branches preserve the complete pending-stack invariant. Closed sourceRebuildPendingStack_descend: actual node/edge/two pushes append parent/pre and child/None rows and preserve all prior rows/cursors.

Domain: BEFORE private2 stack, private12 tuple payloads/owners, None or typed private11 cursors; tree updates/descent also maintained storage and actual succ-field receiver binding. No desired AFTER/frame or SourceOuterMemory, replay or physical layer. Fixed-vertex scope; no semantic coverage, visited frontier or cursor-uniqueness premise/claim.

Acceptance met for five-root dependency batch. Lean4.35.0-rc3 first focused pass: 1 compiled/439 exact cache hits. Log/SHA archived witnesses/rebuild_pending_preparation. Recursive binding preserves predecessors.

Controller boundary 1fbf7737aca2: 1173 sources/9108 roots, healthy. Queue refreshed from hash-matching immutable ledger. Five new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildPendingStack_nativeNext: split pending cursor address equality with active cursor; derive updated validity from actual next contents, otherwise use mutation frame. Aliasing is allowed by the current invariant; do not assume old index unchanged. Then induction on actual scan/while establishes pending-stack preservation/empty final stack. Strengthen semantic row suffix and visited frontier to derive sourceWholeRebuild_realRowCoverage.

Residual: semantic frontier/row coverage; Jungle/parent/clock correspondence; caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

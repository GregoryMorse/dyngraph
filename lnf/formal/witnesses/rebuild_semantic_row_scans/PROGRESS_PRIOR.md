# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn82, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildSemanticPendingRows_descendFrame and sourceRebuildSemanticPendingRows_descend: actual tree-node/edge and tuple pushes protect saved semantic cursors. Actual pending-stack descent identifies allocated parent/child tuple addresses; append parent cursor with semantic receiver/index and child None row.

Closed sourceRebuildSemanticPendingRows_exitClock: actual timestamp array write respects owned interval-cell/private11 separation; reverse dictionary write protects cursor arrays.

Domain: BEFORE maintained storage and semantic row shape; descent adds native pending stack, actual successor field, private11 semantic parent cursor and semantic labels. Actual descent/exit transitions required. Aliasing within original role guards; fixed-vertex scope. No desired AFTER shape/reads/coverage/SourceOuterMemory.

Acceptance met for descent/exit semantic shape. Lean4.35.0-rc3 second focused pass: 1 compiled/455 exact cache hits. First appended-list simplification error fixed; both logs/SHA archived witnesses/rebuild_semantic_row_transitions. Recursive binding preserves predecessors.

Controller boundary 0f43547f3554: 1190 sources/9150 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Three new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildScan_semanticPendingRows and sourceRebuildRootScan_semanticPendingRows: actual scan induction combines native-next shape, maintained history, semantic child decoding, actual descent and exit results. Root source-list contents preserved by private8 separation. Then actual while frontier induction; bind setup/caller and whole real-row coverage.

Residual: scan semantic shape; while frontier/whole coverage; Jungle/parent/clock; caller/sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

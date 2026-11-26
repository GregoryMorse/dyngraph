# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn81, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed semantic pending-row shape: each label identifies an Option semantic node; initialized row reads actual private11 cursor with semantic receiver/index.

Closed sourceRebuildSemanticPendingRow_popFrame and sourceRebuildSemanticPendingRows_pop: actual pop preserves shape in both directions and actual unpack identifies popped row; remaining prefix retains native pending stack and semantic shape.

Closed sourceRebuildSemanticPendingRows_prepare and sourceRebuildSemanticPendingRows_nativeNext: actual preparation protects saved cursors. Actual next preserves receiver while allowing index advance, including saved/active cursor aliases; exhaustion retains payload.

Domain: BEFORE semantic row shape and actual transitions; pop adds owned/native pending stack/unpack, next typed active cursor. Arbitrary aliasing; fixed-vertex scope. No desired AFTER shape/reads/coverage/SourceOuterMemory.

Acceptance met for pop/preparation/next row shape. Lean4.35.0-rc3 two focused passes after meaningful edits; final 1 compiled/454 exact cache hits. Logs/SHA archived witnesses/rebuild_semantic_pending_rows; recursive binding preserves predecessors.

Controller boundary ea6fe40cd192: 1189 sources/9146 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Four new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildSemanticPendingRows_descend and sourceRebuildSemanticPendingRows_exitClock: reuse actual private11 frames for tree-node/edge and tuple pushes; append decoded parent cursor and child None semantic rows. Then real/root scan row-shape induction, actual while frontier induction, setup/caller and whole real-row coverage.

Residual: descent/exit/scan semantic shape; while frontier/whole coverage; Jungle/parent/clock; caller/sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn83, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildScan_semanticPendingRows and sourceRebuildRootScan_semanticPendingRows: actual scan induction preserves row shape across skip, decoded-child descent and exhaustion. Native-next allows saved/active aliases and index advance. Actual history protects GraphInputReads/successor field; private8 separation preserves root-list contents.

Closed sourceRebuildPendingStack_rowsUnique: actual common stack contents and tuple payloads uniquely determine pending row list. Frontier and row-shape scan witnesses can therefore be composed for identical actual rows.

Domain: BEFORE maintained storage/GraphInputReads, private8 root-list array, native pending stack/semantic shape, private11 semantic cursor, successor field and actual native scan. Virtual-root values decode real labels. Fixed-vertex scope. No desired AFTER rows/frontier/coverage/SourceOuterMemory.

Acceptance met for complete scan row shape and actual row uniqueness. Lean4.35.0-rc3 final focused pass: 1 compiled/456 exact cache hits. Explicit semantic-parent arguments fixed; after adding uniqueness, unavailable helper names replaced. All four logs/SHA archived witnesses/rebuild_semantic_row_scans; recursive binding preserves predecessors.

Controller boundary 834bcfaf777d: 1191 sources/9153 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Three new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildWhile_semanticFrontier: induct actual while; pop/unpack semantic row, prepare fresh real/root or resume frontier, combine scan frontier/shape by row uniqueness. Transport storage, graph/source-list/visited and successor-field facts through actual transitions. Then bind actual setup/caller and whole real-row coverage.

Residual: while frontier/whole coverage; Jungle/parent/clock; caller/sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn49, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceTreeAddNode_parentWrites: fresh child allocation protects BEFORE Tree attribute reads; actual parent-field evaluation binds the pred address, actual dictionary assignment sets the node parent to virtual_root, and append protects that entry and virtual_root read.

Closed sourceTreeAddEdge_virtualMutation: actual edge header binds its root to BEFORE virtual_root. When source equals it, real-return is contradictory and the actual edge operation is array append.

Closed sourceRebuildDescend_virtualParentWrites: compose actual add_node, virtual-edge append and two tuple pushes; derive final parent dictionary typing, child entry and exact subscript read.

Domain: ordinary BEFORE virtual_root integer and pred reference reads, actual default operations; arbitrary child/cursor. No desired AFTER reads, SourceOuterMemory or physical layer. Constructor/history derivation of these BEFORE reads is still a composition obligation. Fixed-vertex scope retained.

Acceptance met for three-root batch. Lean4.35.0-rc3 first focused pass: 1 compiled/423 exact cache hits, no errors. One unused-simp warning retained; log/SHA archived witnesses/rebuild_virtual_parent. Recursive versioned binding preserves predecessors.

Controller audit b8e2485e0a7c healthy: 1157 sources/9048 roots. Queue refreshed from hash-matching immutable audited ledger. Three new roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceTreeAddNode_privateStack: BEFORE maintained storage/live, private2 stack ownership and empty payload plus actual add_node should derive protected empty stack using allocation fresh/owner frames, dictionaryWrite_array_frame and root child-list role separation. Extend through virtual-edge append. Then sourceRebuildFirstDescend_parentAndStack composes actual constructor/history root fields, prepare/next stack frames, parent assignment and audited child-pop/while continuation.

Residual: reachable Jungle/parent/clock, chronological graph/caller/semantic-node address layout, complete caller and sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

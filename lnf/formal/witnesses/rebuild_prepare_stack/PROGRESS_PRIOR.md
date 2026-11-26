# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn50, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceTreeAddNode_privateStack: actual allocation protects old private2 ownership/contents; dictionary writes frame the array; produced child-list registry derives append/stack role separation.

Closed sourceTreeAddEdge_virtualPrivateStack: actual virtual-root edge resolves root_succ ownership from Tree fields and protects the separate private stack.

Closed sourceRebuildDescend_virtualParentAndStack: compose actual tree mutations, parent write and two pushes; derive exact parent entry, parent-cursor/child-None tuples and ordered stack.

Closed sourceRebuildDescend_virtualChildWhile: compose with actual next while; derive child preparation at time+1, remaining parent tuple/stack and actual scan/tail.

Domain: BEFORE maintained storage, private2 owner/array, empty stack for composed descent, virtual_root/pred reads, actual default operations/finite next while. Arbitrary child/cursor/time/order; no desired AFTER reads, SourceOuterMemory or physical layer. Constructor/setup/preparation/native-next derivation of these BEFORE facts remains open. Fixed-vertex scope.

Acceptance met for four-root batch. Lean4.35.0-rc3 first focused pass: 1 compiled/424 exact cache hits, no diagnostics. Log/SHA archived witnesses/rebuild_private_stack. Recursive versioned binding preserves predecessors.

Controller audit 7c7ba59c1e58 healthy: 1158 sources/9051 roots. Queue refreshed from hash-matching immutable audited ledger. Four new roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildPrepare_privateStack: BEFORE maintained storage/private2 empty stack, actual prepare; use enter-clock array contents, allocation old-owner frames and actual iterator allocation. Then sourceRebuildNativeNext_emptyStack: cursor two-slot/empty-stack shapes derive separation; actual cursor advance protects stack. Bind constructor/setup/seed/pop facts and compose sourceRebuildFirstDescend_parentAndStack and child while.

Residual: reachable Jungle/parent/clock, chronological graph/caller/semantic-node address layout, complete caller and sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

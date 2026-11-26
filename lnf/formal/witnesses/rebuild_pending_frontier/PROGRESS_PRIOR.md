# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn60, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceTreeAddNode_privateCursor: actual fresh node allocation, child/parent stores and root append protect cursor. Closed sourceTreeAddEdge_privateCursor: actual virtual/real branches protect cursor through owned child-array mutations and parent write.

Closed sourceRebuildTuplePush_privateCursor: fresh allocation and cursor/stack role separation protect cursor. Closed sourceRebuildDescend_privateCursor: compose actual tree-node/edge/two pushes and derive identical AFTER private11 owner/payload. Actual histories transport stack owner and tree succ field.

Domain: BEFORE maintained storage, typed private11 cursor/private2 stack owner; edge/descent also actual BEFORE succ field binding to maintained children address. Ownership roles alone do not identify that address. No AFTER cursor/owner/frame premise, SourceOuterMemory or replay. Fixed-vertex scope; no global frontier/row coverage claim.

Acceptance met for four-root dependency batch. Lean4.35.0-rc3 final focused pass: 1 compiled/434 exact cache hits. Three prior attempts exposed only heap/binder/history-address inference errors; all logs/SHA archived witnesses/rebuild_cursor_protection. Recursive binding preserves predecessors.

Controller audit 64574f4fadd8 healthy: 1168 sources/9086 roots. Queue refreshed from hash-matching immutable audited ledger. Four roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildPre_nativeCursorOwned: cases actual native iterator allocation, derive private11 owner/payload; then formulate/prove stack-frontier invariant for suspended parent row suffixes, pending child None tuples and visited membership. Compose source enumeration/exhaustion to derive sourceWholeRebuild_realRowCoverage.

Residual: global frontier/row coverage; Jungle/parent/clock correspondence; complete caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

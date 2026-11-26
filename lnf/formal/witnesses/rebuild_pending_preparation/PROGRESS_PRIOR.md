# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn64, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildPendingStack_empty: actual typed private2 empty stack establishes the invariant. Closed sourceRebuildPendingStack_push: actual fresh tuple allocation/append extends arbitrary pending rows, deriving new tuple payload/owner and protecting prior tuples and native cursors.

Closed sourceRebuildPendingStack_pop: actual reversed-list pop and executed unpack reads derive the last pending row node/pre, preserve every row in the surviving prefix, and retain popped native cursor validity. Payload protection uses private2/private12/private11 separation.

Domain: BEFORE pending stack invariant contains actual stack/tuple/native cursor contents and ownership only; push also StorageLive and valid cursor. Pop uses actual executed node/pre reads. No desired AFTER state or SourceOuterMemory. Fixed-vertex scope; no cursor uniqueness, visited frontier, traversal coverage or termination premise/claim.

Acceptance met for three-root dependency batch. Lean4.35.0-rc3 final focused pass: 1 compiled/438 exact cache hits. Prior errors: reserved binder, unspecified replacement object, list normalization before tuple decode. All four logs/SHA archived witnesses/rebuild_pending_stack. Recursive binding preserves predecessors.

Controller boundary 1f9e95dcbc48: 1172 sources/9105 roots, healthy. Queue refreshed from hash-matching immutable ledger. Three new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildPendingCursor_prepare: cases actual fresh/resume preparation; fresh derives private11 allocation owner/payload, resume reuses valid cursor. Then establish inactive cursor frames and uniqueness, global pending frontier through actual scan/while, and sourceWholeRebuild_realRowCoverage.

Residual: global frontier/row coverage; Jungle/parent/clock correspondence; caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

# Current proof state — 2026-10-12

Goal active/incomplete; reducible first; R01 turn99; manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildChildPayloadLabelDomain_decoded: existing real-node decoding gives exact encodeNodes child arrays and excludes semantic virtual root. The new global domain quantifies every owned child-list cell, including native contents and real-label membership.

Closed allocation/dictionaryWrite/append/remove preservation: fresh child allocations are empty; actual dictionary writes frame arrays by types; real-label append extends the domain; actual list.remove preserves it without requiring the removed value to be real.

Closed sourceTreeAddNode_childPayloadLabelDomain and sourceTreeAddEdge_childPayloadLabelDomain: actual default node creation and virtual/real edge attachment compose these primitive operations. Closed sourceRebuildTuplePush_childPayloadLabelDomain: private tuple allocation and stack append preserve child arrays through actual owner separation.

Closed sourceRebuildDescend_childPayloadLabelDomain: actual node creation, edge attachment and both tuple pushes compose the invariant, with old stack owner derived through actual allocations.

Domain: BEFORE global child payload invariant, real appended child, actual source operations; descent uses maintained storage and private stack2 owner. No desired AFTER payload/frame, SourceOuterMemory or semantic Jungle certificate. Whole-run provenance for the BEFORE invariant and real yielded child remains open.

Acceptance met for actual descent preservation and exact payload decoding. Focused Lean4.35.0-rc3 pass: 1 compiled/487 exact cache hits, attempt3. Fixed receiver simplification, explicit intermediate heap inference and a shadowed binder. Three logs/SHA retained in witnesses/rebuild_child_payload_labels. Versioned binding passed unchanged 256MiB cap/default recursion. Nine roots registered WIP pending trusted capture/controller audit; whole statuses unchanged.

Controller result observed once: verified 3f2772e90057, 1214 sources/9231 roots; both papers incomplete. Queue refreshed from hash-matching immutable audited ledger.

Next sourceRebuildPrepare_childPayloadLabelDomain: carry global payload domain through actual clock/visited/cursor preparation. Then scan/while: derive real yielded children from semantic graph cursors and root-source provenance, reuse descent, and initialize from actual constructor seed.

Residual: whole-caller encoded child rows and semantic Jungle/parent/clock correspondence; timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

# Current proof state — 2026-10-12

Goal active/incomplete; reducible first; R01 turn100; manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildVisitedInsert_childPayloadLabelDomain and sourceRebuildIntervalStore_childPayloadLabelDomain: actual set mutation frames arrays by types; foreign interval allocation and dictionary store preserve real child payloads.

Closed sourceRebuildEnterClock_childPayloadLabelDomain and sourceRebuildPrepare_childPayloadLabelDomain: executed clock sequence and fresh/resumed native or sorted iterator preparation compose the payload invariant. Newly allocated cursors are foreign roles.

Closed sourceRebuildForeignArraySet_childPayloadLabelDomain and sourceRebuildNext_childPayloadLabelDomain: actual foreign cursor index writes frame owned child cells; next done/sorted branches preserve them directly.

Closed sourceRebuildExitClock_childPayloadLabelDomain: actual interval lookup supplies its foreign owner before slot/reverse writes. Closed sourceRebuildPop_childPayloadLabelDomain: exact reverse-list pop decomposition with private stack2 owner derives child-array separation.

Domain: BEFORE global child payload invariant; next requires native cursor owner11, exit maintained storage, pop stack2 owner. No desired AFTER payload/frame or SourceOuterMemory. Acceptance met for preservation through actual preparation/clock/private operations.

Focused Lean4.35.0-rc3 passed: 1 compiled/488 exact cache hits, attempt4. Corrected mutation-address placeholder, clock lookup binders and exact stack2 pop decomposition. Four logs/SHA retained in witnesses/rebuild_prepared_child_payloads. Versioned binding passed unchanged 256MiB cap/default recursion. Eight roots registered WIP pending trusted capture/controller audit; whole statuses unchanged.

Controller result observed once: verified b09cecfaa2c1, 1215 sources/9240 roots; both papers incomplete. Queue refreshed from hash-matching immutable audited ledger.

Scope review: the global payload predicate covers unrelated old child cells. It cannot be required of the existing arbitrary live-origin whole caller. Next sourceRebuildScopedChildPayloadLabelDomain_seed: restrict to cells fresh relative to this rebuild origin, initialize from actual constructor seed, derive reachable child-cell inclusion, and carry the restriction through primitive/descent/preparation proofs. Then actual scan/while derives real children from graph cursor and root-source provenance.

Residual: whole-caller encoded child rows, semantic Jungle/parent/clock correspondence; timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

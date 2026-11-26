# Current proof state — 2026-10-12

Goal active/incomplete; reducible first; R01 turn101; manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildScopedChildPayloadLabelDomain_initial: baseline-empty addresses cannot already own child cells under liveness. New scoped domain covers only child cells fresh relative to the starting heap, imposing no condition on unrelated old child cells.

Closed sourceRebuildAttributeAssign_scopedChildPayloadLabelDomain: actual attribute stores frame child arrays by object types. Closed sourceTreeConstructor_scopedChildPayloadLabelDomain: actual self/root/child dictionary/parent/optional levels/flags/root list sequence preserves the scoped domain; newly created child lists are empty.

Closed sourceRebuildScopedChildPayloadLabelDomain_seed: actual complete Tree construction and two empty clock dictionary allocations establish scoped payloads from arbitrary live input. No global BEFORE payload assumption is used for the seed.

Carried the explicit baseline-empty guard through the prior allocation, dictionary store, append/remove, node/edge descent, both tuple pushes, visited/interval/enter-clock, fresh/resumed preparation, foreign index write/next/exit and pop conservation arguments. Scoped decoding derives exact encodeNodes arrays excluding semantic virtual root.

Acceptance met: scope obstruction removed while preserving existing arbitrary live-origin caller domain. Actual operations and BEFORE scoped invariant appear in support lemmas; no desired AFTER payload/frame, SourceOuterMemory or semantic Jungle certificate. Yielded-child realness and reachable-cell inclusion are still separate obligations.

Focused Lean4.35.0-rc3 passed: 1 compiled/489 exact cache hits, attempt2. Fixed projected after.heap elimination, explicit optional-level result and seed label/root binders. Two logs/SHA retained in witnesses/rebuild_scoped_child_payloads. Versioned binding passed unchanged 256MiB cap/default recursion. Twenty-one roots registered WIP pending trusted capture/controller audit; whole statuses unchanged.

Controller result observed once: verified c754ba577460, 1216 sources/9248 roots; both papers incomplete. Queue refreshed from hash-matching immutable audited ledger.

Next sourceRebuildWhile_scopedChildPayloadLabelDomain: derive real yielded children from actual graph cursors/root-source provenance; compose prepare/scan/pop/descent/finite while. Prove reachable child cells fresh relative to rebuild origin, then combine seed and decoding into whole-caller encoded rows.

Residual: semantic Jungle/parent/clock correspondence; timestamp order/reverse exactness, sorted traversal, remaining12, whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn41, user-controlled pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed rebuildVisitedInsert_membership: successful actual insertion derives BEFORE/AFTER typed sets and membership exactly inserted value or old membership.

Closed sourceRebuildEnterClock_visitedMembership: actual interval allocation/assignment/reverse-write frames retain that rule; no BEFORE memory interface is supplied.

Closed sourceRebuildPrepare_visitedMembership: actual fresh/resume branches derive exact visited membership and time increment, selected by literal pre=None. Ordinary BEFORE set typing only.

Closed sourceRebuildDescend_visitedFrame and sourceRebuildScan_visitedFrame: actual tree-node/edge operations, tuple pushes, iterator advancement and exit-clock writes preserve existing sets.

Closed sourceRebuildWhile_visitedMonotone: induction on actual pop/prepare/scan/tail derives final set typing and preservation of every previous visited member.

Domain: actual source operations; allocation and primitive object types derive separation. Native/sorted modes included for these visited effects, not sorted traversal correctness. No desired AFTER premise or SourceOuterMemory. Monotonicity alone does not prove reachable coverage, parent/clock correspondence or semantic-only visited values; fixed-vertex scope preserved.

Acceptance met for six-root batch. Lean4.35.0-rc3 second focused pass: 1 compiled/415 exact cache hits. First attempt elaboration errors corrected; two unused simp argument warnings retained. Both logs/SHA archived witnesses/rebuild_visited_evolution; versioned binding preserves predecessors.

Controller audit 9196e661ae42 healthy: 1149 sources/9009 roots including exhaustion batch. Queue refreshed from matching immutable audited ledger. Current six roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRedSeqRegistration_rootEnumerationLabels: compose actual registration/seed graph-key coverage with real semantic registration labels/root1/virtual0 and setup contents; derive actual allsources integer preimages. Bind source-list values through actual caller allocation, then decode root iteration and carry visited/tree/clock invariants through actual while.

Residual: reachable Jungle/parent/clock, root source argument and sorted traversal, complete chronological caller/semantic address binding; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

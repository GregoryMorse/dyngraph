# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn40, user-controlled pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildNativeNext_rowObservation: actual native next derives nonnegative cursor index and exact indexed yield/exhausted length bound from BEFORE cursor/row reads.

Closed sourceRebuildScan_nativeExhaustionCoverage: induction through actual visited skips derives descent time unchanged or visited-set value preservation plus true membership for every remaining row position. Primitive cursor/exit-clock writes protect sets by object type; observed guards provide coverage.

Closed sourceRebuildScan_nativeZeroWholeRow: index-zero specialization covers every semantic successor on actual exhaustion.

Closed sourceRebuildPreScan_nativeWholeRow: actual iterator allocation derives index-zero cursor, semantic graph reads and preserved visited set, then composes whole-row coverage. No desired AFTER premise or coverage certificate.

Domain: real-node fixed-vertex native order-none traversal; ordinary BEFORE GraphInputReads/visited-set typing. Standalone scan requires actual cursor typing; composed constructor derives it. Outcome is a universal descent/exhaustion disjunction. A resumed nonzero cursor covers only its remaining suffix. Root source-value semantics, sorted traversal and full DFS correctness are not asserted; no SourceOuterMemory.

Acceptance met for four-root batch. Lean4.35.0-rc3 third focused pass: 1 compiled/413 exact cache hits. Corrected only actual elaboration/helper/bound-lemma errors; all three logs/SHA retained under witnesses/rebuild_exhaustion_coverage. Versioned binding preserves predecessors.

Latest observed controller audit 32e6176925d0: 1148 sources/9005 roots, healthy. Queue refreshed from hash-matching immutable audited ledger; 0 prior and four current roots remain WIP relative to that boundary. No manual full audit/poll or whole-status promotion.

Next sourceRebuildEnterClock_visitedMembership: unfold actual rebuildVisitedInsert; derive exact updated membership and set typing, then compose interval allocation and reverse dictionary-write set frames. Use this with actual prepare/descent/while induction for visited monotonicity and semantic tree/clock reads.

Residual: root source-value/sorted mode, reachable Jungle/parent/clock, complete chronological caller/semantic address binding; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

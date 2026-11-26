# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn39, user-controlled pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed arrayMutation_semanticGraphReads and sourceRebuildNativeNext_semanticGraphReads: actual cursor array writes preserve semantic graph dictionary/reference/set reads by ordinary object types.

Closed sourceRebuildNativeNext_semanticChild: audited decoder plus realChildren derives a real semantic successor from every actual native yield, at any local scan index.

Closed sourceRebuildNativeNext_cursorContents: actual next yields cursor [same source,index+1]; actual done retains [same source,index]. No AFTER premise or address separation certificate.

Closed sourceRebuildScan_nativeSemanticChild: induction across actual visited skips composes these frames and yields either exit time+1 or actual descent into a real semantic successor with an observed false visited guard.

Domain: ordinary BEFORE GraphInputReads and typed native cursor referencing a real node row; actual order-none operations. Logical cursor representation; no physical Python iterator claim. This disjunction does not prove exhaustion visited every successor or derive parent/tree/clock correspondence. Fixed-vertex edge-update scope preserved; no SourceOuterMemory.

Acceptance met for five-root batch. Lean4.35.0-rc3 second focused pass: 1 compiled/406 exact cache hits. First attempt had elaboration/induction-index errors; corrected, both logs/SHA retained under witnesses/rebuild_semantic_next. Versioned binding validates unchanged predecessor sources/templates; no unchanged rechecking.

Controller audit d638350281e2 healthy: 1147 sources/9000 roots including prior semantic setup batch. Queue refreshed from matching audited ledger. Current five roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildScan_nativeExhaustionCoverage: generalize cursor index; cases actual native next, derive indexed yield/exhausted bound from encoded row; induction over actual scan skips proves visited suffix coverage. Compose audited index-zero creation for whole-row coverage, then actual visited-set evolution through descent/clock/while.

Residual: root source-value semantics/sorted mode, reachable Jungle/parent/clock, complete chronological graph/caller/semantic address binding; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

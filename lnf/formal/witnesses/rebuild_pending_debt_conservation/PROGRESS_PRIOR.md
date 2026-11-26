# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn75, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildSemanticPendingDebt_descendFrame and sourceRebuildSemanticPendingDebt_exitFrame: executed descent/clock exit protect actual saved cursor ownership/payload and visited contents, giving exact semantic debt frames. Reverse directions derive old addresses from BEFORE valid cursor, not an assumed AFTER frame.

Closed sourceRebuildSemanticPendingDebt_scanOutcome by actual finite native scan induction: exhaustion preserves every saved row obligation exactly; descent partitions BEFORE saved debt into AFTER debt or the same BEFORE obligation for the actual descended child. That child is decoded in semantic successors and actually unvisited AFTER descent. Aliased active/saved cursors allowed; visited skips preserve all debt.

Domain: BEFORE maintained storage/GraphInputReads, private8 source-list array, pending stack, private11 active semantic cursor, typed visited and actual tree successor field. Virtual-root saved debt supported; fixed-vertex scope. No SourceOuterMemory/desired AFTER/coverage premise.

Acceptance met for saved-obligation scan batch. Lean4.35.0-rc3 focused pass: 1 compiled/448 exact cache hits. First attempt shadowed the induction heap name in ownership separation; second required explicit intermediate heap types. Fixed both. All three logs/SHA archived witnesses/rebuild_semantic_pending_scan; recursive binding preserves predecessors.

Controller boundary 1d4e0389c22a: 1183 sources/9134 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Three new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildScan_pendingDebtConservation: strengthen actual scan induction to return pushed rows/current suffix and saved-debt partition with the same actual decoded child, then prove obligation union equality. Reuse head-step pendingSuffixOutcome proofs. Then actual while frontier/root0-source binding and whole real-row coverage.

Residual: frontier/whole coverage; Jungle/parent/clock; caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

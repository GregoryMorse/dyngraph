# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn56, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed maintainedHistory_existingOwner: actual freshness and unchanged mutation owner maps preserve every existing owner; no graph content preservation asserted for generic history.

Closed sourceRebuildEnterClock_semanticGraphReads and sourceRebuildExitClock_semanticGraphReads: actual visited/interval/slot/reverse effects protect semantic graph reads using private visited ownership and actual maintained storage.

Closed sourceRebuildPre_semanticGraphReads and sourceRebuildPrepare_semanticGraphReads: fresh native/sorted iterator allocation and actual fresh/resume preparation preserve graph reads.

Closed sourceRebuildScan_semanticGraphReads and sourceRebuildWhile_semanticGraphReads: induction on actual native scan and complete finite while composes pop, clock, iterator, descent and tail; actual histories derive private visited-owner persistence across iterations.

Domain: arbitrary semantic node/root/successor lists, ordinary BEFORE maintained storage/GraphInputReads and private visited owner for entry/preparation/while; actual runs. No desired AFTER reads/owners, SourceOuterMemory, oracle or physical layer. Fixed-vertex edge-update scope; no sorted whole-loop or totality claim.

Acceptance met for seven-root batch. Lean4.35.0-rc3 first focused pass: 1 compiled/430 exact cache hits, no diagnostics. Log/SHA archived witnesses/rebuild_traversal_graph; recursive versioned binding preserves predecessors.

Controller audit 68fa2daab1a8 healthy: 1164 sources/9071 roots. Queue refreshed from hash-matching immutable audited ledger. Seven new roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceWholeRebuild_semanticGraphReads: use actual setup semantic read protection and derive private3 visited owner; backend seed private frame protects both; compose sourceRebuildSetupSeed_maintained, complete native while, and fresh return tuple. Then chronological caller/semantic-node address layout and Jungle/parent/clock correspondence.

Residual: hierarchy/timestamps; chronological graph/caller/address layout; complete caller and sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

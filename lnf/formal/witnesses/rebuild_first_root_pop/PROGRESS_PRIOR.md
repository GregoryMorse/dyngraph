# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn43, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildEnterClock_arrayContents: successful actual visited insertion and interval/reverse writes preserve existing arrays by object-kind separation.

Closed sourceRebuildRootPre_realCursor and sourceRebuildRootPrepare_realCursor: actual fresh root0/native preparation allocates [reference allsources, integer0], retains root-list contents and increments time exactly once.

Closed sourceRebuildRootPrepare_nextRealLabel: actual next yield after preparation has a real semantic label, composing audited root decoding.

Closed sourceRebuildSetup_rootListOwned and sourceBackendSeed_privateArrayContents: actual setup derives private root-list ownership/live storage; existing constructor private frames and clock allocations protect its payload through actual seed.

Closed sourceRebuildSetupSeed_rootPrepareContents: compose actual setup, literal root0/default tree-clock seed and fresh preparation to derive complete concatenated root-list contents and cursor.

Domain: ordinary BEFORE storage live/source-array/dictionary types; setup derives ownership. No desired AFTER reads or SourceOuterMemory. Native fresh root preparation; fixed-vertex scope. Real-next result uses already-proved BEFORE root-list real preimages. Actual initial pop and whole caller/while continuation remain open.

Acceptance met for seven-root batch. Both focused builds passed Lean4.35.0-rc3; final 1 compiled/417 exact cache hits, no diagnostics. Logs/SHA archived witnesses/rebuild_root_preparation; recursive versioned binding preserves predecessors.

Controller audit 4e997ca458e5 healthy: 1151 sources/9019 roots. Queue refreshed from hash-matching immutable audited ledger. Current seven roots WIP pending trusted Stop capture/controller audit; whole statuses unchanged.

Next sourceRebuildSetupSeed_firstPopRoot: derive actual setup tuple/stack contents and ownership, preserve through seed using existing private frames, reduce first pop to node0/pre=None while framing allsources, then compose preparation/root decoding.

Residual: reachable Jungle/parent/clock, chronological graph/caller/semantic-node address layout, complete caller and sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

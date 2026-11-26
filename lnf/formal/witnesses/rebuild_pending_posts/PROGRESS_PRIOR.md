# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn90, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed actual interval payload frames through tree node/edge effects, tuple pushes and descent. Ownership separates interval lists from tree children and private stack. Actual slot1 integer writes preserve two-slot integer-entry/optional-integer-exit shape, even if receiver aliases the interval row.

Closed sourceRebuildNext_intervalPayloadShape, sourceRebuildDescend_intervalPayloadShape, sourceRebuildExitClock_intervalPayloadShape and sourceRebuildScan_intervalPayloadShape by actual branches. Closed sourceRebuildEnterClock_intervalPayloadShape, sourceRebuildPrepare_intervalPayloadShape and sourceRebuildWhile_intervalPayloadShape: new entry supplies shape, old keys/payloads survive actual writes and private-stack pops.

Closed sourceBackendSeed_intervalPayloadShape: actual empty clock derives shape vacuously. Closed sourceWholeRebuild_intervalPayloadShape including return allocation. Closed sourceRedSeqRegistration_wholeRebuildIntervalPayloads: actual caller composition supplies owned two-slot integer-entry/optional-integer-exit rows for every in-scope real vertex.

Domain: generic scan/while require BEFORE maintained storage, stack ownership, successor-field binding and payload shape; actual setup/default seed derive all four. Caller uses actual initialization/registration/chronological seed/source allocation, injective root1/virtual0 labels and fixed vertex coverage. No AFTER payload/reads, completed-post premise or SourceOuterMemory.

Acceptance met for native interval shape, with None still permitted. Lean4.35.0-rc3 four final focused passes: one compiled each, 465/466/467/468 exact cache hits. Eight attempt logs/SHA archived in witnesses/rebuild_interval_payload. Versioned binding preserves predecessors.

Controller boundary 340ffe259529: 1200 sources/9172 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Fifteen new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildScan_pendingPostConservation: induct actual scan; tie unfinished None posts to active/pending rows. Use native cursor ownership, actual descent pushes and executed exit writes. Then while empty stack eliminates unfinished posts.

Residual: completed exits; native child/parent domains; Jungle/parent/clock semantic correspondence; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

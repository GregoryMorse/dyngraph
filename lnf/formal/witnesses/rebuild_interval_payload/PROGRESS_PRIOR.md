# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn89, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildDescend_intervalDictionaryFrame and sourceRebuildScan_intervalDictionaryFrame: actual node/edge writes, tuple pushes, cursor advance and exit reverse writes preserve the interval dictionary. Generic maintained histories permit interval deletion and cannot supply this frame.

Closed sourceRebuildPrepare_visitedIntervalDomain, sourceRebuildWhile_visitedIntervalDomain and sourceRebuildWhile_visitedIntervalReferences: executed entry stores its interval reference, old keys survive actual writes, and actual while induction derives references with interval-list ownership for visited labels.

Closed sourceWholeRebuild_visitedIntervalReferences: actual setup/default seed supply storage and empty visited domain; return allocation preserves lookup and ownership. Closed sourceRedSeqRegistration_wholeRebuildIntervalReferences: compose audited caller visitation to obtain an owned interval reference for every in-scope real vertex.

Domain: actual finite preparation/scan/while/whole rebuild; BEFORE storage, visited typing and interval-key domain only for generic loop. Setup derives the domain. Caller derives input from actual initialization/registration/chronological seed/source allocation, injective root1/virtual0 labels and fixed vertex coverage. No AFTER reads/coverage or SourceOuterMemory.

Acceptance met for owned interval references. Lean4.35.0-rc3 three final focused passes: one compiled each, 462/463/464 exact cache hits. Six attempt logs/SHA archived in witnesses/rebuild_interval_domain; recursive binding preserves predecessors.

Controller boundary 686f8b86a503: 1197 sources/9165 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Seven new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildWhile_intervalPayloadShape: induct executed entry/prepare/scan/while, use ownedArrayStore_values and actual arraySet_result; frame old interval payloads via ownership. Derive two-slot integer/None-or-integer shape. Integer post completion still needs executed exits and pending-obligation conservation.

Residual: payload shape/exit completion; native child/parent domains; Jungle/parent/clock semantic correspondence; sorted traversal; remaining12; whole R01/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

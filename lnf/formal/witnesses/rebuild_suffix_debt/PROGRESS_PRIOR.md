# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn67, manual pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRebuildSetupSeed_pendingStack: actual setup allocates singleton root0/None tuple stack; actual seed protects its contents and owners, yielding the complete pending invariant with valid None cursor.

Closed sourceWholeRebuild_pendingStackEmpty: actual setup/seed derive maintained storage, succ receiver and pending invariant; actual finite native while yields empty stack; fresh return allocation protects empty contents and private2 ownership.

Domain: ordinary BEFORE StorageLive and GraphCellRegistry, actual whole native rebuild, fixed-vertex edge updates. No supplied BEFORE loop invariant, desired AFTER state, SourceOuterMemory or semantic coverage oracle. Sorted traversal and termination remain open.

Acceptance met for two-root whole-run storage batch. Lean4.35.0-rc3 final focused pass: 1 compiled/441 exact cache hits. Attempts 1-2 found heap inference ambiguity and an incorrect liveness projection; corrected both. Three logs/SHA archived witnesses/whole_rebuild_pending_stack; recursive versioned binding preserves original/predecessor sources/templates.

Controller boundary 68ef2b90b7ed: 1175 sources/9117 roots, healthy. Queue refreshed from hash-matching immutable audited ledger. Two new roots WIP pending trusted capture/controller audit; whole statuses unchanged.

Next sourceRebuildPendingStack_frontierFrame: define semantic obligations for actual pending None nodes or cursor remaining suffixes; derive native next/skip preservation modulo actual visited additions from audited graph rows/cursor observations. Then compose descent push/pop/preparation for sourceWholeRebuild_realRowCoverage. Empty stack alone does not establish coverage.

Residual: semantic frontier/row coverage; Jungle/parent/clock correspondence; caller/sorted traversal; remaining12; whole R01/domain review/D3/snapshot_binding; UF correction/constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates.

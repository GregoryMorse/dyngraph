# Current proof state — 2026-10-10

Goal active: both papers, reducible first; completion flags false. D3/snapshot_binding partial; immutable UF rejection witness reused, correction prepared/unapplied.

Closed: sourceAddNodeDfs_rowKeyDomain composes fresh and other-key lookups to transport child/interval key domains {0} union registered vertices through a complete default registration. SourceDfsRegistrationHistory admits only chronological actual SourceAddNodeDfsRun calls; sourceDfsRegistrationHistory_rowKeyDomain inducts those calls using existing maintained-storage projections. sourceInitDfs_registrationRowKeyDomain derives initial domains and storage from literal initialization and preceding NativeGraphInputReads; no supplied live/storage/domain/current-read certificate.

Exact domain: default literal init_dfs then default add_node_dfs calls; preexisting native graph input is not assumed synchronized with registered vertices. No deletion, restore, callbacks or UF do_dfs identification is asserted. Key presence alone does not prove Jungle/interval correctness or semantic-node/reference coverage.

Both targets passed first attempt Lean4.35.0-rc3 commit470d5ce: 1 compiled/270 and 1 compiled/272 exact cache hits. Four declarations registered; DFS_REGISTRATION_DOMAINS_SOURCE_BINDING.json preserves original initializer/old-row bindings. Byte-exact logs/SHA archived witnesses/dfs_registration_domains. Queue refreshed from matching audited pre-edit ledger; controller metadata retained. New roots WIP pending controller audit; whole statuses unchanged.

Next exact lemma sourceDfsRestore_rowKeyDomain: native captured snapshot row domains plus actual SourceDfsRestoreRun imply target child/interval domains equal captured domains, using sourceDfsRestore_targetData and native copied-dictionary lookups. Then compose chronological caller registration/restoration and derive reference reads from maintained registries; do not supply desired AFTER reads. Review first-five R01 acceptance against graph/DFS virtual0 domain.

Residual: exact caller graph synchronization/initialization; legal deletion/interleaved restore and UF do_dfs/rebuild; all17 Jungle/clock/root/current bindings and enabled callbacks; snapshot capture-registration, DFS/sweep/rebuild/shared rejection/cleanup and ownership. Snapshot binding next, D1/D2/repair/caller/totality/native/physical/cost/final gates separate.

R01 active: turn2/3, total2/96. Full acceptance unmet; counters not extended. Last allowance turn must close reviewed scope or checkpoint for review.

# Current proof state — 2026-10-11

Goal active/incomplete; reducible first; R01 turn13, user-controlled pauses only. D3/snapshot_binding partial; audited UF witness reused; correction prepared/unapplied.

Closed sourceRedSeqInsertionRollbackRun_rowDomains/rowReferences: actual insertion capture/probe/restore/crosscheck/withdrawal preserves ALL child/interval key domains, including absent keys, and derives fresh array-backed references with captured values. This ends before caller cleanup; saved rollback need not preserve row addresses.

Closed sourceRedSeqDeletionRun_caught_rowDomains/rowReferences: every complete caught deletion, including paired reinsertion/enabled crosscheck and diagnostic outcome, preserves original domains and supplies array-backed rows. No desired AFTER premise. sourceRedSeqStateRun_caughtDeletionCalls_keyCoverage and _outerReads compose actual constructor with induction on actual caught-deletion calls, deriving graph-plus-virtual0 coverage and all first-five reads for this restricted history. Accepted calls, driver existence/exception continuation and full history are not inferred.

Focused Lean4.35.0-rc3 commit470d5ce pass: 1 compiled/344 exact cache hits; six roots/imports/axiom prints registered. CALLER_ROLLBACK_ROW_DOMAINS_SOURCE_BINDING preserves predecessors. Four logs/SHA retained witnesses/caller_rollback_row_domains; first four roots passed attempt1, added history composition passed attempt4 after retained diagnostics.

Last verified checkpoint remains 8610abf95a4c, 1120 sources/8903 roots. Previous immutable capture rejected unsupported .sha256 evidence paths; diagnostic preserved, checksum files renamed to supported .sha256.md without changing bytes/guards. Prior three plus current six roots remain WIP pending trusted Stop capture/controller audit. Queue refreshed from hash-matching audited git ledger, not WIP. Whole statuses unchanged.

Next lemma sourceOuterStart_registryDictionaryFrame: actual insertion startup preserves child/interval dictionary objects. Compose fresh visited/window frames, typed dictionaries versus actual array edits, and role-separated parent/level writes for reparent. Then extend over actual literal-body phases; exact frames transport native-key coverage without assuming inverse semantic labels. This is a finite dependency of R01 first-five acceptance.

Residual: whole R01 accepted/probe and chronological caller coverage, semantic layout/reachable cleanup incidence, all17 Jungle/clock/root/bindings/callbacks; whole D3/snapshot_binding; UF constructor/rebuild/rejection/cleanup; D1/D2/repair/caller/totality/native/physical/cost/both-paper gates. Fixed-vertex EDGE scope only.

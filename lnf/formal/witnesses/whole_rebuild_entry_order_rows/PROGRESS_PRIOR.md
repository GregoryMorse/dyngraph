# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn157; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Nine roots derive strict entry order among initialized pending tuples and the prepared active entry later than suspended entries. Actual pop derives the prefix and resumed-node position; fresh entry uses clock bounds and its exact timestamp. Native preparation preserves observations through iterator allocation. Native scan preserves ordering through skip, parent re-push plus a fresh unentered child, and exit.

Exact domain: Actual finite native order=None pop/preparation and scan in fixed-vertex scope, with BEFORE storage ownership, clock bounds, actual pending rows and their entry ordering. Pop/preparation additionally uses derived pending-node uniqueness; scan uses actual cursor ownership and child-field layout. None-cursor tuples are unentered and exempt until preparation. Every AFTER ordering follows actual source transitions, without desired AFTER observations, Jungle or SourceOuterMemory premises. Whole-loop ordering and termination are not claimed.

Acceptance met for actual pop/preparation and scan entry ordering; whole-loop composition remains open. Focused Lean4.35.0-rc3 passed the changed target; all attempt logs/SHA retained. Nine roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary 6f843e0890d4 verified 1328 sources/9578 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildWhile_pendingEntryOrderHistory: induct on the exact native while derivation, using popPrepare and scan_pendingEntryOrder, propagated clock bounds and existing pending-key/distinct frontiers. Identify existential row lists with sourceRebuildPendingStack_rows_eq; seed singleton ordering is vacuous. Then combine proved open rows, unfinished-post coverage and node uniqueness for ordered bracket induction toward interval_laminar and ancestry_intervals. Reverse correspondence, sorted ordering, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.

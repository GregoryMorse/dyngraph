# Current proof state — 2026-10-13

Goal active/incomplete; R01 turn147; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Eleven roots define entry observations and universal existing-parent entry ordering, prove exact entry equivalences for actual exit/iterator/pop and other-key entry, preserve ordering through those transitions, and compose fresh entry with cursor allocation into actual preparation. Empty child rows plus reverse incidence derive the fresh node no-outgoing condition.

Exact domain: Actual maintained native BEFORE storage and executed exit, iterator, pop, enter or prepare transitions. Exit and fresh preparation reuse existing payload clock bounds; native cursor/stack/visited ownership excludes aliases. Fresh preparation requires only BEFORE no outgoing parent edge when pre=None, derivable from empty child data and reverse incidence. No desired AFTER reads, ordering or SourceOuterMemory premise. Existing-parent ordering is conditional on actual entry rows; full row coverage remains a separate constructed caller result.

Acceptance met for existing-parent ordering through executed exit/iterator/pop and fresh/resume preparation. Focused Lean4.35.0-rc3 passed the changed target; all attempt logs/SHA retained. Eleven roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary cc99902dc4d5 verified 1294 sources/9476 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceRebuildDescend_parentEntryOrder: derive the fresh child interval absence from the actual visited guard and interval/visited key invariant; combine exact parent dictionary overwrite and interval frames with existing ordering. Then compose actual scan/while with pending fresh-node empty-row invariants and decode paper parent_strict on completed caller rows. Injectivity, laminarity, distinct events, ancestry_intervals, reverse correspondence, sorted traversal, arbitrary legal histories, whole R01/D3/snapshot_binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.

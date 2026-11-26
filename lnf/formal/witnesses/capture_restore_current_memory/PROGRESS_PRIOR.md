# Current proof state — 2026-10-17

Goal active/incomplete; R01 turn172; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness preserved; correction prepared/unapplied.

Closed: Four roots derive current child and interval row-address functions with exactly the saved semantic children and pre/post values after actual native capture/insertion-or-deletion-probe/restore. Parent and complete reverse-clock reads equal their saved semantic values; the same executions derive all six snapshot payloads, tree-object preservation, graph payload frames and both caller graph registries. Row identity may change; no unchanged AFTER state is assumed.

Exact domain: Fixed semantic vertices; ordinary BEFORE outer memory and snapshot payload reads. Insertion uses the existing Jungle parent/pre/post correspondence and actual literal insertion execution; deletion uses actual whole native deletion execution at the encoded operands. Both use actual snapshot and restore runs and BEFORE caller graph storage. No desired AFTER row reads, SourceOuterMemory, or future storage certificate is an input to the source-composition roots.

Acceptance met for semantic row relocation through actual capture/probe/restore. Focused Lean4.35.0-rc3 passed the changed target; all attempt logs/SHA retained. Four roots/versioned binding registered for trusted capture/controller audit. No whole-scope promotion.

Controller boundary 45b23e91f266 verified 1366 sources/9663 roots. Queue refreshed from hash-matching immutable audited ledger; both papers incomplete.

Residual and exact next lemma/tactic: Next sourceCaptureInsertionRestore_currentJungle: use RestoredOuterRows to select fresh row layouts, derive storage ownership and level typing from actual current snapshot/storage, and assemble SourceOuterMemory with the saved semantic tree/clock and literal bindings. Reuse the same helper for deletion; review all17 current-read clauses. Whole legal-history closure, chronological graph/caller binding, sorted ordering, snapshot caller binding, UF correction/constructor/rebuild/rejection/cleanup, D1/D2/repair/caller/totality/native/physical/cost and both-paper gates remain open.

# Current proof state — 2026-10-22

Goal active/incomplete; R01 turn284; manual pauses only; reducible first. D3/snapshot_binding partial; audited UF witness retained; correction prepared/unapplied.

Closed: sourceRebuildWhile_savedDictionaryFrame proves every BEFORE native dictionary with private ownership survives the actual rebuild loop, by induction on its real prepare/scan/descend operations. sourceUfRebuild_dfsSavedDictionaryFrame extends this through root-list allocation, setup, seed, return tuple and caller DFS assignments. sourceUfFallbackFailure_savedDictionaryFrame composes this protection with the actual interrupted sweep: original saved dictionary contents and ownership survive from BEFORE DFS through ValueError.

Exact domain: BEFORE StorageLive, successor GraphCellRegistry, native dictionary type and private owner; actual DFS rebuild and, for fallback, caller private ownership plus actual SourceUfFallbackFailureRun. Dictionary token is arbitrary. No AFTER reads/frames, unchanged-state assumption, SourceOuterMemory or normal-return sweep. Saved arrays, referenced rows and original target dictionaries with non-private roles are outside this dictionary clause.

Acceptance met for original private dictionary protection through actual DFS and failed sweep; captured arrays/rows and catch/rejection remain open. Captured arrays/rows and full caller history remain open; recursive binding pending resource failure. Lean4.35.0-rc3 passed: two new modules, all logs/SHA and exact cache counts retained. Three Lean roots registered; recursive source-binding validation pending the preserved 256 MiB failure, for trusted capture/controller audit; no whole row promotion.

Controller boundary 9b9ec9445dc3 verified 1550 sources/10082 roots. Queue refreshed from its hash-matching audited ledger.

Residual and exact next lemma/tactic: R01/D3/snapshot_binding partial. Next sourceUfFallbackFailure_savedInputs_arrays: use actual pending-stack/cursor provenance to protect captured arrays and saved referenced rows through DFS; combine with completed dictionary protection and failed-sweep memory, then bind catch/rejection cleanup/helper. General saved-input transport is not yet complete. Full caller histories/branch selection, DSU semantics, D1/D2 repair/caller, totality/physical/library/cost and both papers open. Recursive source gate pending preserved256MiB failure; correction prepared/unapplied, general_restoration_proved=false.

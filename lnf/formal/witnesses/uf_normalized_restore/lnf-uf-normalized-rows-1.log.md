Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[340/340] Compile LNF.Reducible.SourceUfNormalizedRows
LNF/Reducible/SourceUfNormalizedRows.lean:41:84: error: Application type mismatch: The argument
  slice
has type
  arraySliceAssign before✝.heap (Value.reference row✝.row) (Value.reference row✝.source) = some heap✝
but is expected to have type
  arraySliceAssign before✝.heap (Value.reference (ufNormalizeSavedRow payload row✝).row)
      (Value.reference (ufNormalizeSavedRow payload row✝).source) =
    some ?m.78
in the application
  SourceUfSavedRowRestoreRun.restore targetRead sourceRead slice
LNF/Reducible/SourceUfNormalizedRows.lean:42:6: error: Type mismatch
  ih
has type
  SourceUfSavedRowsRestoreLoop oldRows savedRows (ufNormalizeSavedRows payload rows✝) middle✝ after✝
but is expected to have type
  SourceUfSavedRowsRestoreLoop oldRows savedRows (List.map (ufNormalizeSavedRow payload) rows✝)
    { heap := ?m.78, owners := before✝.owners } after✝
LNF/Reducible/SourceUfNormalizedRows.lean:62:6: error: Type mismatch: After simplification, term
  keys
 has type
  @Eq (List Int) (List.map UfSavedRow.key rows) order✝
but is expected to have type
  @Eq (List Int) (List.map (UfSavedRow.key ∘ ufNormalizeSavedRow payload) rows) order✝

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfNormalizedRows; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfNormalizedRows.log

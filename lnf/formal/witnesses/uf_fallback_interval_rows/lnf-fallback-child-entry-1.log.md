Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[571/571] Compile LNF.Reducible.SourceUfFallbackChildEntry
LNF/Reducible/SourceUfFallbackChildEntry.lean:72:5: warning: Variable name `reads` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _reads

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfFallbackChildEntry.lean:73:5: warning: Variable name `items` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _items

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfFallbackChildEntry.lean:263:7: error: Invalid projection: Projections cannot be used on functions, and
  frames.right.right.right.right.right
has function type
  ∀ (rows : List UfSavedRow),
    (∀ (row : UfSavedRow),
        row ∈ rows →
          readSubscript captured.heap (Value.reference saved.intervalRows) (Value.integer row.key) =
              some (Value.reference row.row) ∧
            readSubscript captured.heap (Value.reference saved.dfs.intervals) (Value.integer row.key) =
                some (Value.reference row.source) ∧
              data.dfs.intervals row.key = some row.values) →
      ∀ (row : UfSavedRow), row ∈ rows → after.heap row.source = captured.heap row.source

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackChildEntry; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackChildEntry.log

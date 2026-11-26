Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[569/569] Compile LNF.Reducible.SourceUfFallbackChildReceiver
LNF/Reducible/SourceUfFallbackChildReceiver.lean:56:5: warning: Variable name `reads` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _reads

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfFallbackChildReceiver.lean:57:5: warning: Variable name `items` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _items

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceUfFallbackChildReceiver.lean:249:14: error(lean.unknownIdentifier): Unknown identifier `snapshotTupleValues_injective`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfFallbackChildReceiver; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfFallbackChildReceiver.log

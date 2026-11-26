Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[481/545] Compile LNF.Reducible.SourceCallerConstructedGraphMemory
LNF/Reducible/SourceCallerConstructedGraphMemory.lean:15:5: warning: Variable name `virtualLabel` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _virtualLabel

Note: This linter can be disabled with `set_option linter.unusedVariables false`
[545/545] Compile LNF.Reducible.SourceCallerConstructedOuterHeap
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:51:44: error: Application type mismatch: The argument
  rfl
has type
  ?m.332 = ?m.332
but is expected to have type
  True
in the application
  And.intro rfl
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:51:48: error: Application type mismatch: The argument
  rfl
has type
  ?m.336 = ?m.336
but is expected to have type
  True
in the application
  And.intro rfl
LNF/Reducible/SourceCallerConstructedOuterHeap.lean:55:44: error: Application type mismatch: The argument
  rfl
has type
  ?m.378 = ?m.378
but is expected to have type
  True
in the application
  And.intro rfl

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerConstructedOuterHeap; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerConstructedOuterHeap.log

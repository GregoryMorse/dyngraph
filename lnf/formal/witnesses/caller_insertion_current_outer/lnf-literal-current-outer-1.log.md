Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[248/249] Compile LNF.Reducible.SourceDfsLiteralNilOnlyRoot
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:50:11: error(lean.unknownIdentifier): Unknown identifier `Reach`

Note: It is not possible to treat `Reach` as an implicitly bound variable here because the `autoImplicit` option is set to `false`.
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:60:8: warning: declaration uses `sorry`
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:63:5: warning: Variable name `memory` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _memory

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:64:5: warning: Variable name `different` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _different

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:64:35: warning: Variable name `parent` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _parent

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:65:5: warning: Variable name `initialFalse` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _initialFalse

Note: This linter can be disabled with `set_option linter.unusedVariables false`
LNF/Reducible/SourceDfsLiteralNilOnlyRoot.lean:66:5: warning: Variable name `initial` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _initial

Note: This linter can be disabled with `set_option linter.unusedVariables false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsLiteralNilOnlyRoot; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsLiteralNilOnlyRoot.log

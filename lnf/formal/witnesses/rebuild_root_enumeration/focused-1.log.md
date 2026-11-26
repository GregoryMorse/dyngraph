Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[417/417] Compile LNF.Reducible.SourceRebuildRootEnumeration
LNF/Reducible/SourceRebuildRootEnumeration.lean:88:62: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.integer` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Expression.integer`
  [apply] `Value.integer`
LNF/Reducible/SourceRebuildRootEnumeration.lean:88:46: error(lean.invalidDottedIdent): Invalid dotted identifier notation: The expected type of `.integer` could not be determined

Hint: Using one of these would be unambiguous:
  [apply] `Expression.integer`
  [apply] `Value.integer`
LNF/Reducible/SourceRebuildRootEnumeration.lean:94:6: error: Type mismatch: After simplification, term
  zeroMember
 has type
  0 = label (some root) ∨ 0 ∈ keys ∧ ¬0 = label (some root)
but is expected to have type
  0 ∈ keys
LNF/Reducible/SourceRebuildRootEnumeration.lean:85:14: warning: This simp argument is unused:
  List.mem_append

Hint: Omit it from the simp argument list.
  [apply] simp [rootKey]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildRootEnumeration; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildRootEnumeration.log

Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[460/461] Compile LNF.Reducible.SourceRebuildPendingRowsIdentity
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:14:27: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:14:27: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp at encoded

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:27:10: error: Type mismatch: After simplification, term
  congrArg (fun values => values[0]?) (Object.array.inj (Option.some.inj payload))
 has type
  [Value.integer first.snd.fst, first.snd.snd][0]? = [Value.integer second.snd.fst, second.snd.snd][0]?
but is expected to have type
  first.snd.fst = second.snd.fst
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:29:10: error: Type mismatch: After simplification, term
  congrArg (fun values => values[1]?) (Object.array.inj (Option.some.inj payload))
 has type
  [Value.integer first.snd.fst, first.snd.snd][1]? = [Value.integer second.snd.fst, second.snd.snd][1]?
but is expected to have type
  first.snd.snd = second.snd.snd
LNF/Reducible/SourceRebuildPendingRowsIdentity.lean:34:12: error(lean.unknownIdentifier): Unknown identifier `congrArg₂`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPendingRowsIdentity; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPendingRowsIdentity.log

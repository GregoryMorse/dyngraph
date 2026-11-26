Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[345/345] Compile LNF.Reducible.SourceCallerRollbackRowDomains
LNF/Reducible/SourceCallerRollbackRowDomains.lean:29:26: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp only [readSubscript, view.typed, entry, same]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceCallerRollbackRowDomains.lean:148:22: error: failed to infer `have` declaration type
LNF/Reducible/SourceCallerRollbackRowDomains.lean:200:18: error: Application type mismatch: The argument
  Eq.trans entry (congrArg some same)
has type
  readSubscript after.heap (Value.reference layout.dfs.successors) (Value.integer key) = some (Value.reference cell)
but is expected to have type
  some value = some (Value.reference cell)
in the application
  Exists.intro cell (Eq.trans entry (congrArg some same))
LNF/Reducible/SourceCallerRollbackRowDomains.lean:208:18: error: Application type mismatch: The argument
  Eq.trans entry (congrArg some same)
has type
  readSubscript after.heap (Value.reference layout.intervals) (Value.integer key) = some (Value.reference cell)
but is expected to have type
  some value = some (Value.reference cell)
in the application
  Exists.intro cell (Eq.trans entry (congrArg some same))

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerRollbackRowDomains; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerRollbackRowDomains.log

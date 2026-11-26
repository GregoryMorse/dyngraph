Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[450/450] Compile LNF.Reducible.SourceCallerSeedClockReads
LNF/Reducible/SourceCallerSeedClockReads.lean:31:38: error: No goals to be solved
LNF/Reducible/SourceCallerSeedClockReads.lean:36:26: error: Application type mismatch: The argument
  read
has type
  data.reverse ↑stamp = none
but is expected to have type
  none = encodedClockNode label none
in the application
  Exists.intro none read
LNF/Reducible/SourceCallerSeedClockReads.lean:40:28: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [encodedClockNode, same, virtualLabel, zero]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`
LNF/Reducible/SourceCallerSeedClockReads.lean:42:35: warning: `simp` already closes the goal

Hint: Use `simp` instead of `simpa`:
  [apply] simp [encodedClockNode, same, labelled]

Note: This linter can be disabled with `set_option linter.unnecessarySimpa false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSeedClockReads; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSeedClockReads.log

Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[462/462] Compile LNF.Reducible.SourceCallerSeedRetainedRejection
LNF/Reducible/SourceCallerSeedRetainedRejection.lean:121:44: error: Application type mismatch: The argument
  childRow
has type
  original.children key = some values
but is expected to have type
  some values = some values
in the application
  ⟨typed, childRow⟩
LNF/Reducible/SourceCallerSeedRetainedRejection.lean:121:97: error: Application type mismatch: The argument
  intervalRow
has type
  original.intervals key = some intervals
but is expected to have type
  some intervals = some intervals
in the application
  ⟨otherTyped, intervalRow⟩

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceCallerSeedRetainedRejection; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceCallerSeedRetainedRejection.log

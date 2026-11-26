Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[625/626] Compile LNF.Reducible.SourceRebuildWhileIntervalAncestry
LNF/Reducible/SourceRebuildWhileIntervalAncestry.lean:112:24: error: Application type mismatch: The argument
  typed
has type
  Option Int
of sort `Type` but is expected to have type
  ∃ post_1,
    cell = Value.reference start ∧
      popped start = some (Object.array [Value.integer post, sourceIntervalPostValue post_1])
of sort `Prop` in the application
  Exists.intro post typed
LNF/Reducible/SourceRebuildWhileIntervalAncestry.lean:121:24: error: Application type mismatch: The argument
  typed
has type
  Option Int
of sort `Type` but is expected to have type
  ∃ post_1,
    cell = Value.reference start ∧
      prepared.heap start = some (Object.array [Value.integer post, sourceIntervalPostValue post_1])
of sort `Prop` in the application
  Exists.intro post typed

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildWhileIntervalAncestry; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildWhileIntervalAncestry.log

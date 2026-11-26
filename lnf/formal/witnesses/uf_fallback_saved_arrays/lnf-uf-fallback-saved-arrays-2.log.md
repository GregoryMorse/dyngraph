Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[551/561] Compile LNF.Reducible.SourceRebuildSavedArrayDescent
[552/561] Compile LNF.Reducible.SourceRebuildSavedArrayPreparation
[560/561] Compile LNF.Reducible.SourceRebuildSavedArrayLoop
LNF/Reducible/SourceRebuildSavedArrayLoop.lean:141:86: error: Application type mismatch: The argument
  poppedTyped
has type
  popped✝ address = some (Object.array values)
but is expected to have type
  before✝.heap address = some (Object.array ?m.299)
in the application
  sourceRebuildPrepare_savedArray owned poppedTyped

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildSavedArrayLoop; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildSavedArrayLoop.log

Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[530/530] Compile LNF.Reducible.SourceUfSweepHeader
LNF/Reducible/SourceUfSweepHeader.lean:71:61: error: Application type mismatch: The argument
  trivial
has type
  True
but is expected to have type
  sourceOfflineObjectClosed origin.heap ?m.72
in the application
  sourceOfflinePrivateMemory_allocate memory trivial
LNF/Reducible/SourceUfSweepHeader.lean:72:63: error: Application type mismatch: The argument
  trivial
has type
  True
but is expected to have type
  sourceOfflineObjectClosed origin.heap ?m.81
in the application
  sourceOfflinePrivateMemory_allocate first.left trivial

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfSweepHeader; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfSweepHeader.log

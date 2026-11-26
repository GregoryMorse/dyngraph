Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[426/426] Compile LNF.Reducible.SourceRebuildPrepareStack
LNF/Reducible/SourceRebuildPrepareStack.lean:39:52: error: Application type mismatch: The argument
  allocate
has type
  allocateOwned { heap := visitedHeap✝, owners := before.owners } cell✝ (StorageRole.intervalList node)
      (Object.array [Value.integer time, Value.none]) =
    some allocated✝
but is expected to have type
  allocateOwned before ?m.209 ?m.211 ?m.213 =
    some { heap := afterHeap✝, owners := { heap := after✝, owners := allocated✝.owners }.owners }
in the application
  allocation_oldOwner ?m.215 owned allocate
LNF/Reducible/SourceRebuildPrepareStack.lean:39:33: error: Application type mismatch: The argument
  visitedStack
has type
  visitedHeap✝ stack = some (Object.array values)
but is expected to have type
  before.heap stack = some ?m.214
in the application
  allocation_oldOwner visitedStack

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildPrepareStack; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildPrepareStack.log

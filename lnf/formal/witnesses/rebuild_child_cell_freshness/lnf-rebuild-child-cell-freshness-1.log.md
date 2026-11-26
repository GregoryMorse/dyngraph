Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[494/494] Compile LNF.Reducible.SourceRebuildChildCellFreshness
LNF/Reducible/SourceRebuildChildCellFreshness.lean:58:3: error: unknown tactic
LNF/Reducible/SourceRebuildChildCellFreshness.lean:57:95: error: unsolved goals
baseline : Heap
before after : OwnedHeap
address : Nat
role : StorageRole
object : Object
extension : SourceHeapOccupancyExtension baseline before.heap
run : allocateOwned before address role object = some after
⊢ baseline address = none

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildChildCellFreshness; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildChildCellFreshness.log

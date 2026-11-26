Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[453/453] Compile LNF.Reducible.SourceRebuildScanPendingKeys
LNF/Reducible/SourceRebuildScanPendingKeys.lean:44:6: error: Type mismatch: After simplification, term
  cursorOwned
 has type
  before✝.owners cursor = some (StorageRole.privateStorage 11)
but is expected to have type
  before.owners cursor = some (StorageRole.privateStorage 11)
LNF/Reducible/SourceRebuildScanPendingKeys.lean:45:73: error: Application type mismatch: The argument
  next
has type
  SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap (some child✝) nextHeap✝
but is expected to have type
  SourceRebuildNextRun none (Value.reference cursor) ?m.114 before.heap ?m.115 ?m.111
in the application
  sourceRebuildNext_treeSetFrames owned next
LNF/Reducible/SourceRebuildScanPendingKeys.lean:89:6: error: Type mismatch: After simplification, term
  cursorOwned
 has type
  before✝.owners cursor = some (StorageRole.privateStorage 11)
but is expected to have type
  before.owners cursor = some (StorageRole.privateStorage 11)
LNF/Reducible/SourceRebuildScanPendingKeys.lean:90:73: error: Application type mismatch: The argument
  next
has type
  SourceRebuildNextRun none (Value.reference cursor) index✝ before✝.heap none nextHeap✝
but is expected to have type
  SourceRebuildNextRun none (Value.reference cursor) ?m.722 before.heap ?m.723 ?m.719
in the application
  sourceRebuildNext_treeSetFrames owned next

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanPendingKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanPendingKeys.log

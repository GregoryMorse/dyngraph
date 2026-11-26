Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[441/441] Compile LNF.Reducible.SourceRebuildScanConstructedKeys
LNF/Reducible/SourceRebuildScanConstructedKeys.lean:110:90: error: Application type mismatch: The argument
  sameKeys
has type
  SnapshotSameChildParentKeys childData parentData
but is expected to have type
  { heap := nextHeap✝, owners := before✝.owners }.owners stack = some (StorageRole.privateStorage token)
in the application
  ih nextStorage (sourceRebuildRowContents_ownedTreeFrame storage rows treeFrame) sameKeys

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceRebuildScanConstructedKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceRebuildScanConstructedKeys.log

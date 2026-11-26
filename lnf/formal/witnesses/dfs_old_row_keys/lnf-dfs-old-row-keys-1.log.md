Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[270/270] Compile LNF.Reducible.SourceDfsOldRowKeys
LNF/Reducible/SourceDfsOldRowKeys.lean:129:36: error: Application type mismatch: The argument
  nodeIntervalFrame.right
has type
  nodeAdded.owners intervals = before.owners intervals
but is expected to have type
  nodeAdded.owners intervals = some StorageRole.intervalDictionary
in the application
  sourceVirtualTreeAddEdge_clockPayloadFrame nodeStorage edge intervals StorageRole.intervalDictionary
    nodeIntervalFrame.right
LNF/Reducible/SourceDfsOldRowKeys.lean:136:6: error: Type mismatch: After simplification, term
  storedOld
 has type
  (match intervalled.heap intervals with
    | some (Object.dictionary entries iterationOrder) => entries key
    | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
    | x => none) =
    match edgeHeap intervals with
    | some (Object.dictionary entries iterationOrder) => entries key
    | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
    | x => none
but is expected to have type
  (match intervalled.heap intervals with
    | some (Object.dictionary entries iterationOrder) => entries key
    | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
    | x => none) =
    match before.heap intervals with
    | some (Object.dictionary entries iterationOrder) => entries key
    | some (Object.array entries) => if 0 ≤ key then entries[key.toNat]? else none
    | x => none

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceDfsOldRowKeys; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceDfsOldRowKeys.log

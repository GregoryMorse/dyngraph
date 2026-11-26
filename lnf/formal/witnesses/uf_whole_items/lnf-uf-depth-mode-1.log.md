Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[260/260] Compile LNF.Reducible.SourceUfDepthMode
LNF/Reducible/SourceUfDepthMode.lean:55:32: error: don't know how to synthesize placeholder for argument `heap`
context:
before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap
self address target : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
childRows intervalRows : List UfSavedRow
outer : List Value
name : String
anchor : readAttribute before.heap (Value.reference address) "succ" = some (Value.reference target)
nonParent : name ≠ "parent"
nonRank : name ≠ "rank"
nonTree : name ≠ "dfs_tree"
nonIntervals : name ≠ "dfs_int"
nonReverse : name ≠ "dfs_revint"
nonLp : name ≠ "lp"
nonLoopParent : name ≠ "loopParent"
nonType : name ≠ "looptype"
nonCount : name ≠ "loopcounts"
nonWork : name ≠ "work"
nonSize : name ≠ "last_size"
capture : SourceUfInsertionCaptureRun self targets saved before links captured
operations : SourceUfOperationsRun captured probe
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe prefixState
childRestore :
  SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children childRows prefixState childState
interleave : SourceUfDfsInterleaveRun targets.tree saved.dfs childState interState
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals intervalRows interState rowState
reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse saved.dfs.reverse rowState after
loopRun : SourceUfLoopRestoreRun self outer forestAfter final
entries : String → Option Value
order : List String
typed : before.heap address = some (Object.attributes entries order)
capturedFrame : captured.heap address = before.heap address
capturedAnchor : readAttribute captured.heap (Value.reference address) "succ" = some (Value.reference target)
probeAnchor : readAttribute probe.heap (Value.reference address) "succ" = some (Value.reference target)
prefixAnchor : readAttribute prefixState.heap (Value.reference address) "succ" = some (Value.reference target)
probeFrame :
  readAttribute probe.heap (Value.reference address) name = readAttribute captured.heap (Value.reference address) name
prefixFrame :
  readAttribute prefixState.heap (Value.reference address) name =
    readAttribute probe.heap (Value.reference address) name
capturedRead :
  readAttribute captured.heap (Value.reference address) name = readAttribute before.heap (Value.reference address) name
prefixRead :
  readAttribute prefixState.heap (Value.reference address) name =
    readAttribute before.heap (Value.reference address) name
currentEntries : String → Option Value
currentOrder : List String
currentTyped : prefixState.heap address = some (Object.attributes currentEntries currentOrder)
childFrame : childState.heap address = prefixState.heap address
interFrame : interState.heap address = childState.heap address
intervalFrame : rowState.heap address = interState.heap address
reverseFrame : after.heap address = rowState.heap address
atForest :
  readAttribute after.heap (Value.reference address) name = readAttribute before.heap (Value.reference address) name
afterAnchor : readAttribute after.heap (Value.reference address) "succ" = some (Value.reference target)
afterTyped : after.heap address = some (Object.attributes currentEntries currentOrder)
lp✝ forest✝ source✝ list✝ : Nat
bound✝ restored✝ : OwnedHeap
lpLocal : outer[6]? = some (Value.reference lp✝)
forestLocal : outer[7]? = some (Value.reference source✝)
linksLocal : outer[8]? = some (Value.reference list✝)
lpWrite : ownedTreeAttributeAssign after self "lp" (Value.reference lp✝) = some bound✝
forestRead : sourceOfflineDsuForest bound✝.heap lp✝ = some forest✝
forestRestore : SourceShallowDictionaryRestoreRun forest✝ source✝ bound✝ restored✝
linksRestore : SourceUfRestoreValuesRun list✝ restored✝ forestAfter
lpFrame :
  readAttribute bound✝.heap (Value.reference address) name = readAttribute after.heap (Value.reference address) name
boundEntries : String → Option Value
boundOrder : List String
boundTyped : bound✝.heap address = some (Object.attributes boundEntries boundOrder)
forestFrame : restored✝.heap address = bound✝.heap address
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfDepthMode; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfDepthMode.log

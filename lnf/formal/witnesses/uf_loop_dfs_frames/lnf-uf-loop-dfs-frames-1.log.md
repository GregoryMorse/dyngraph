Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[257/257] Compile LNF.Reducible.SourceUfLoopDfsFrames
LNF/Reducible/SourceUfLoopDfsFrames.lean:30:21: error: don't know how to synthesize implicit argument `address`
  @sourceUfOperations_namedFieldFrame captured probe ?m.67 name nonParent nonRank operations
context:
before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap
self address target : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
childRows intervalRows : List UfSavedRow
outer : List Value
name : String
field : readAttribute before.heap (Value.reference address) name = some (Value.reference target)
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
forestRun : SourceUfForestRestoreRun self outer after forestAfter
loopRun : SourceUfLoopRestoreRun self outer forestAfter final
entries : String → Option Value
order : List String
typed : before.heap address = some (Object.attributes entries order)
capturedFrame : captured.heap address = before.heap address
capturedField : readAttribute captured.heap (Value.reference address) name = some (Value.reference target)
⊢ Nat
LNF/Reducible/SourceUfLoopDfsFrames.lean:30:7: error: failed to infer `have` declaration type
LNF/Reducible/SourceUfLoopDfsFrames.lean:25:85: error: unsolved goals
before captured probe prefixState childState interState rowState after forestAfter final : OwnedHeap
self address target : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
childRows intervalRows : List UfSavedRow
outer : List Value
name : String
field : readAttribute before.heap (Value.reference address) name = some (Value.reference target)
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
forestRun : SourceUfForestRestoreRun self outer after forestAfter
loopRun : SourceUfLoopRestoreRun self outer forestAfter final
entries : String → Option Value
order : List String
typed : before.heap address = some (Object.attributes entries order)
capturedFrame : captured.heap address = before.heap address
capturedField : readAttribute captured.heap (Value.reference address) name = some (Value.reference target)
⊢ readAttribute final.heap (Value.reference address) name = some (Value.reference target)
LNF/Reducible/SourceUfLoopDfsFrames.lean:93:13: error: invalid 'by' tactic, expected type has not been provided
LNF/Reducible/SourceUfLoopDfsFrames.lean:95:13: error: invalid 'by' tactic, expected type has not been provided
LNF/Reducible/SourceUfLoopDfsFrames.lean:101:13: error: invalid 'by' tactic, expected type has not been provided

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfLoopDfsFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfLoopDfsFrames.log

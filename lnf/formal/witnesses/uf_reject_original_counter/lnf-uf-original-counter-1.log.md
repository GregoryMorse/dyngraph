Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[360/360] Compile LNF.Reducible.SourceUfRejectOriginalCounter
LNF/Reducible/SourceUfRejectOriginalCounter.lean:37:43: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self tuple : Nat
childRows intervalRows : List UfSavedRow
count : Int
field : readAttribute before.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
outer : List Value
tree ints rev snap childOld intervalOld childTarget : Nat
snapshot : DfsRestoreInputs
prefixState slicedState childState interState rowState reverseState forestAfter : OwnedHeap
outerUnpack : SourceUfTupleUnpackRun 17 tuple before outer
treeLocal : outer[0]? = some (Value.reference tree)
intsLocal : outer[1]? = some (Value.reference ints)
revLocal : outer[2]? = some (Value.reference rev)
snapLocal : outer[3]? = some (Value.reference snap)
childLocal : outer[4]? = some (Value.reference childOld)
intervalLocal : outer[5]? = some (Value.reference intervalOld)
innerUnpack : SourceUfTupleUnpackRun 6 snap before (snapshotTupleValues snapshot)
prefixRun : SourceUfInsertionRestorePrefixRun self tuple before prefixState
childSlices : SourceUfSavedRowsRestoreRun childOld snapshot.children childRows prefixState slicedState
childField : readAttribute slicedState.heap (Value.reference tree) "succ" = some (Value.reference childTarget)
childDictionary : SourceShallowDictionaryRestoreRun childTarget childOld slicedState childState
interleave : SourceUfDfsInterleaveRun tree snapshot childState interState
intervalRestore : SourceUfOldRowsRestoreRun ints intervalOld snapshot.intervals intervalRows interState rowState
reverseRestore : SourceShallowDictionaryRestoreRun rev snapshot.reverse rowState reverseState
loopRun : SourceUfLoopRestoreRun self outer forestAfter after
prefixField : readAttribute prefixState.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
attrs : String → Option Value
order : List String
typed : prefixState.heap self = some (Object.attributes attrs order)
sliceFrame : slicedState.heap self = prefixState.heap self
childFrame : childState.heap self = slicedState.heap self
interFrame : interState.heap self = childState.heap self
intervalFrame : rowState.heap self = interState.heap self
reverseFrame : reverseState.heap self = rowState.heap self
reverseField : readAttribute reverseState.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
lp✝ forest✝ source✝ list✝ : Nat
bound✝ restored✝ : OwnedHeap
lpLocal : outer[6]? = some (Value.reference lp✝)
forestLocal : outer[7]? = some (Value.reference source✝)
linksLocal : outer[8]? = some (Value.reference list✝)
lpWrite : ownedTreeAttributeAssign reverseState self "lp" (Value.reference lp✝) = some bound✝
forestRead : sourceOfflineDsuForest bound✝.heap lp✝ = some forest✝
forestRestore : SourceShallowDictionaryRestoreRun forest✝ source✝ bound✝ restored✝
linksRestore : SourceUfRestoreValuesRun list✝ restored✝ forestAfter
boundField : readAttribute bound✝.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
boundAttrs : String → Option Value
boundOrder : List String
boundTyped : bound✝.heap self = some (Object.attributes boundAttrs boundOrder)
forestFrame : restored✝.heap self = bound✝.heap self
⊢ Heap
LNF/Reducible/SourceUfRejectOriginalCounter.lean:102:40: error: don't know how to synthesize placeholder for argument `heap`
context:
before captured inserted probed final : OwnedHeap
self successors predecessors token : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
links : List UfSavedLink
x y count : Int
storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse successors
predRegistry : GraphCellRegistry before predecessors
selfOwned : before.owners self = some (StorageRole.privateStorage token)
notFrame : token ≠ 0
original : readAttribute before.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
succCell predCell : Nat
succValues predValues : List Int
yReceiver : Value
xRead : readSubscript before.heap (Value.reference successors) (Value.integer x) = some (Value.reference succCell)
yRead : readSubscript before.heap (Value.reference successors) (Value.integer y) = some yReceiver
predRead : readSubscript before.heap (Value.reference predecessors) (Value.integer y) = some (Value.reference predCell)
succRow : before.heap succCell = some (Object.set (List.map Value.integer succValues))
predRow : before.heap predCell = some (Object.set (List.map Value.integer predValues))
hadSucc hadPred : Bool
dfs :
  SourceCallerInsertionDfsRun targets.tree targets.children targets.intervals targets.reverse successors x y inserted
    probed
error : Bool
completion : UfRejectCompletion
succEntries : Int → Option Value
succOrder : List Int
succTyped : before.heap successors = some (Object.dictionary succEntries succOrder)
predEntries : Int → Option Value
predOrder : List Int
predTyped : before.heap predecessors = some (Object.dictionary predEntries predOrder)
capture : SourceUfInsertionCaptureRun self targets saved before links captured
successor : sourceUfEdgeWasPresent captured.heap successors x y = some hadSucc
predecessor : sourceUfEdgeWasPresent captured.heap predecessors y x = some hadPred
edge : SourceCallerEdgeRun NativeGraphSetMethod.add successors predecessors x y captured inserted
guards :
  sourceUfNewlyAdded captured.heap successors x y = [] ∧
    captured = captured ∧ hadSucc = decide (y ∈ succValues) ∧ hadPred = decide (x ∈ predValues)
registration : SourceUfCallerRegistrationRun self successors predecessors targets x y captured captured
attrs : String → Option Value
order : List String
typed : before.heap self = some (Object.attributes attrs order)
captureFrame : captured.heap self = before.heap self
capturedTyped : captured.heap self = some (Object.attributes attrs order)
history :
  MaintainedBackendHistory targets.tree targets.children targets.intervals targets.reverse successors before captured
capturedOwned : captured.owners self = some (StorageRole.privateStorage token)
capturedStorage :
  CallerGraphStorage captured targets.tree targets.children targets.intervals targets.reverse successors predecessors
edgeFrame : inserted.heap self = captured.heap self
insertedOwned : inserted.owners self = some (StorageRole.privateStorage token)
dfsFrame : probed.heap self = inserted.heap self
probedField : readAttribute probed.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
dryAfter✝ cleaned✝ restored✝ : OwnedHeap
body✝ : Nat
childRows✝ intervalRows✝ : List UfSavedRow
dry :
  SourceUfDryCallRun { self := self, tree := targets.tree, intervals := targets.intervals } x y probed dryAfter✝
    UfDryRunOutcome.escape body✝
cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred dryAfter✝ cleaned✝
restore : SourceUfInsertionRestoreRun self saved.tuple childRows✝ intervalRows✝ cleaned✝ restored✝
finish : SourceUfRejectReturnRun self error restored✝ final completion
dryField : readAttribute dryAfter✝.heap (Value.reference self) "rejected_ops" = some (Value.integer count)
dryAttrs : String → Option Value
dryOrder : List String
dryTyped : dryAfter✝.heap self = some (Object.attributes dryAttrs dryOrder)
cleanupFrame : cleaned✝.heap self = dryAfter✝.heap self
⊢ Heap

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRejectOriginalCounter; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRejectOriginalCounter.log

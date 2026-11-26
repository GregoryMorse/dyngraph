Lean (version 4.35.0-rc3, x86_64-unknown-linux-gnu, commit 470d5ce1400764999581fd26d5d72b00d990b0f4, Release)
[354/354] Compile LNF.Reducible.SourceUfRestoreGraphFrames
LNF/Reducible/SourceUfRestoreGraphFrames.lean:108:41: error: don't know how to synthesize placeholder for argument `heap`
context:
before after : OwnedHeap
self address : Nat
targets : UfInsertionTargets
saved : UfInsertionSaved
childRows intervalRows : List UfSavedRow
entries : Int → Option Value
order : List Int
typed : before.heap address = some (Object.dictionary entries order)
owned : before.owners address = some (StorageRole.privateStorage 5)
tupleTyped : before.heap saved.tuple = some (Object.array (ufInsertionTupleValues targets saved))
registry : TreeFieldRegistry before targets.tree
childRead : readAttribute before.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
forestRead : readAttribute before.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
forestOwned : before.owners targets.forest = some (StorageRole.privateStorage 72)
targetOwners :
  ∀ (target : Nat),
    target ∈ [targets.children, targets.intervals, targets.reverse, targets.parents, targets.types] →
      before.owners target ≠ some (StorageRole.privateStorage 5)
nonTarget :
  ∀ (target : Nat),
    target ∈ [targets.children, targets.intervals, targets.reverse, targets.parents, targets.types] → address ≠ target
snapshot : DfsRestoreInputs
prefixState slicedState childState interState rowState reverseState forestAfter : OwnedHeap
prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple before prefixState
outerUnpack : SourceUfTupleUnpackRun 17 saved.tuple before (ufInsertionTupleValues targets saved)
forestRun : SourceUfForestRestoreRun self (ufInsertionTupleValues targets saved) reverseState forestAfter
loopRun : SourceUfLoopRestoreRun self (ufInsertionTupleValues targets saved) forestAfter after
interleave : SourceUfDfsInterleaveRun targets.tree snapshot childState interState
reverseRestore : SourceShallowDictionaryRestoreRun targets.reverse snapshot.reverse rowState reverseState
innerUnpack : SourceUfTupleUnpackRun 6 saved.dfsTuple before (snapshotTupleValues snapshot)
intervalRestore :
  SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows snapshot.intervals intervalRows interState rowState
prefixFrame : prefixState.heap address = before.heap address
prefixOwners : prefixState.owners = before.owners
prefixRegistry : TreeFieldRegistry prefixState targets.tree
prefixChild :
  readAttribute prefixState.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
prefixForest :
  readAttribute prefixState.heap (Value.reference targets.lp) "djs_forest" = some (Value.reference targets.forest)
treeAttrs : String → Option Value
treeOrder : List String
treeTyped : prefixState.heap targets.tree = some (Object.attributes treeAttrs treeOrder)
currentLpAttrs : String → Option Value
currentLpOrder : List String
currentLpTyped : prefixState.heap targets.lp = some (Object.attributes currentLpAttrs currentLpOrder)
entries✝ : Int → Option Value
slices : SourceUfSavedRowsRestoreLoop saved.childRows snapshot.children childRows prefixState slicedState
sliced : slicedState.heap address = prefixState.heap address
sliceOwners : slicedState.owners = prefixState.owners
treeSlice : slicedState.heap targets.tree = prefixState.heap targets.tree
lpSlice : slicedState.heap targets.lp = prefixState.heap targets.lp
childField :
  readAttribute slicedState.heap (Value.reference targets.tree) "succ" = some (Value.reference targets.children)
childDictionary : SourceShallowDictionaryRestoreRun targets.children saved.childRows slicedState childState
iteration : prefixState.heap saved.childRows = some (Object.dictionary entries✝ (List.map UfSavedRow.key childRows))
child : childState.heap address = slicedState.heap address
slicedRegistry : TreeFieldRegistry slicedState targets.tree
slicedAttrs : String → Option Value
slicedOrder : List String
slicedTyped : slicedState.heap targets.tree = some (Object.attributes slicedAttrs slicedOrder)
childTree : childState.heap targets.tree = slicedState.heap targets.tree
childOwners : childState.owners = slicedState.owners
childRegistry : TreeFieldRegistry { heap := childState.heap, owners := slicedState.owners } targets.tree
childRegistryActual : TreeFieldRegistry childState targets.tree
ownedChild : childState.owners address = some (StorageRole.privateStorage 5)
inter : interState.heap address = childState.heap address ∧ interState.owners address = childState.owners address
interval : rowState.heap address = interState.heap address
reverse : reverseState.heap address = rowState.heap address
preForest : reverseState.heap address = before.heap address
ownersToForest : reverseState.owners = before.owners
lpChild : childState.heap targets.lp = slicedState.heap targets.lp
lpInter : interState.heap targets.lp = childState.heap targets.lp
lpInterval : rowState.heap targets.lp = interState.heap targets.lp
lpReverse : reverseState.heap targets.lp = rowState.heap targets.lp
⊢ Heap
LNF/Reducible/SourceUfRestoreGraphFrames.lean:89:25: warning: This simp argument is unused:
  OwnedHeap.mk.injEq

Hint: Omit it from the simp argument list.
  [apply] simp_all only [true_and]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
LNF/Reducible/SourceUfRestoreGraphFrames.lean:89:45: warning: This simp argument is unused:
  true_and

Hint: Omit it from the simp argument list.
  [apply] simp_all only [OwnedHeap.mk.injEq]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`

Traceback (most recent call last):
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/control/verify_low_threads.py", line 30, in <module>
    namespace['main']()
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_remote.py [explicit lower threading only]", line 54, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 185, in main
  File "/home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/tools/verify_serial.py [explicit remote adapter]", line 168, in compile_all
RuntimeError: Lean compilation failed (1) for LNF.Reducible.SourceUfRestoreGraphFrames; see /home/morse/codex-lnf-formal-20261006-source-repair-trace/repo/lnf/formal/.lake/lean435_remote/LNF.Reducible.SourceUfRestoreGraphFrames.log

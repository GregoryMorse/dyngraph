module

public import LNF.Reducible.SourceCallerDictionaryTypes

public section

/-! Dictionary type through actual complete DFS/capture/prepare/binder
    transitions. No unchanged contents or desired parent map is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDfsSnapshot_dictionaryType {before after : OwnedHeap} {dictionary tree children intervals reverse tuple : Nat} {snapshot : DfsRestoreInputs}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) :=
  existingObjectFrame_dictionaryType typed (sourceDfsSnapshot_existingFrame run)

theorem sourceCallerDeletionPrepareRun_dictionaryType {before after : OwnedHeap} {dictionary tree children intervals reverse : Nat}
    {source target : Int} {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerDeletionPrepareRun tree children intervals reverse source target before kind moved snapshot after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | skipped => exact typed
  | captured classify subtree save =>
    exact sourceDfsSnapshot_dictionaryType
      (existingObjectFrame_dictionaryType typed (sourceCallerSubtree_existingFrame subtree)) save

theorem sourceCallerInsertionDfsRun_dictionaryType {before after : OwnedHeap} {dictionary tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerInsertionDfsRun tree children intervals reverse graph source target before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | @execute V instanceV J x y layout successors env hierarchy clock produced treeAddress childAddress intervalAddress reverseAddress graphAddress sourceLabel targetLabel graphReads reads parents pre post actual =>
    have shaped : CallerGraphStorage before layout.children.tree layout.children.dictionary layout.intervals layout.reverse layout.graph pred := by
      simpa only [treeAddress,childAddress,intervalAddress,reverseAddress,graphAddress] using storage
    have initial := callerGraphStorage_successors shaped
    have memory := jointBackendStorage_outerMemory (maintainedStorage_currentJoint initial rfl graphReads) reads
    exact sourceMaintainedHistory_dictionaryType typed (sourceInsertionLiteral_sourceHistory initial memory parents pre post actual)

theorem sourceDeletionWhole_dictionaryType {before after : OwnedHeap} {dictionary tree children intervals reverse graph pred : Nat} {source target : Int}
    (storage : CallerGraphStorage before tree children intervals reverse graph pred)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceDeletionWholeRun tree children intervals reverse graph pred source target before after) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) :=
  sourceMaintainedHistory_dictionaryType typed (sourceDeletionWhole_effect (callerGraphStorage_successors storage) run).1

theorem sourceRedSeqDeletionBinderRun_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {outcome : SourceLnfDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after outcome) : ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | returned prepare dfsOperands probe lnfOperands callback =>
    have prepared := (sourceCallerDeletionPrepareRun_memory memory prepare).1
    exact sourceLnfDeletionCallbackRun_dictionaryType
      (sourceDeletionWhole_dictionaryType prepared.storage (sourceCallerDeletionPrepareRun_dictionaryType typed prepare) probe) callback
  | rethrow prepare dfsOperands probe lnfOperands callback restore =>
    have prepared := (sourceCallerDeletionPrepareRun_memory memory prepare).1
    have current := sourceLnfDeletionCallbackRun_dictionaryType
      (sourceDeletionWhole_dictionaryType prepared.storage (sourceCallerDeletionPrepareRun_dictionaryType typed prepare) probe) callback
    cases restore with
    | skipped => exact current
    | restored actual => exact sourceDfsRestore_dictionaryType current actual

end LNF.Reducible.DfsD3

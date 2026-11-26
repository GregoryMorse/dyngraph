module

public import LNF.Reducible.SourceUfFallbackCounterFrame

public section

/-! Exact counter/return behavior from the probed caller state through actual
fallback increment, failure, cleanup, whole restore helper and reject tail.
Binding the original pre-call counter through caller preamble remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem assign_set {before after : OwnedHeap} {self address : Nat} {name : String}
    {value : Value} {values : List Value}
    (typed : before.heap address = some (.set values))
    (run : ownedTreeAttributeAssign before self name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap self <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ self := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

private theorem assign_graph {before after : OwnedHeap} {self graph : Nat}
    {name : String} {value : Value}
    (registry : GraphCellRegistry before graph)
    (run : ownedTreeAttributeAssign before self name value = some after) :
    GraphCellRegistry after graph := by
  have owners := ownedTreeAttributeAssign_owners run
  obtain ⟨entries,order,typed⟩ := registry.typed
  have frame := ufAttributeAssign_dictionaryFrame typed run
  refine ⟨by simpa only [owners] using registry.owned,⟨entries,order,frame.trans typed⟩,?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference graph) (.integer key) = some value := by
    simpa only [readSubscript,frame] using read
  obtain ⟨cell,values,reference,owned,setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell,values,reference,by simpa only [owners] using owned,(assign_set setRead run).trans setRead⟩


theorem sourceUfFallbackReject_counterAndCompletion
    {probed entered failed cleaned restored final : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token tuple : Nat}
    {x y rejected fallbackCount : Int} {mode : Option Nat}
    {hadSucc hadPred error : Bool} {completion : UfRejectCompletion}
    {childRows intervalRows : List UfSavedRow}
    (live : StorageLive probed) (registry : GraphCellRegistry probed graph)
    (owned : probed.owners self = some (.privateStorage token))
    (original : readAttribute probed.heap (.reference self) "rejected_ops" = some (.integer rejected))
    (increment : ownedTreeAttributeAssign probed self "fallback_ops" (.integer (fallbackCount + 1)) = some entered)
    (fallback : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest mode entered failed)
    (cleanup : SourceUfRejectGraphCleanupRun graph pred x y hadSucc hadPred failed cleaned)
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    readAttribute final.heap (.reference self) "rejected_ops" = some (.integer (rejected + 1)) ∧
    completion = (if error then .raisedIrreducible else .returnedFalse) := by
  have enteredOwned : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners increment] using owned
  have enteredField := (ufAttributeAssign_namedFieldFrame (by decide : "rejected_ops" ≠ "fallback_ops") increment).trans original
  have failedField := (sourceUfFallbackFailure_callerNamedFieldFrame
    (ownedTreeAttributeAssign_live live increment) (assign_graph registry increment) enteredOwned
    (by decide : "rejected_ops" ≠ "dfs_tree") (by decide : "rejected_ops" ≠ "dfs_int")
    (by decide : "rejected_ops" ≠ "dfs_revint") fallback).trans enteredField
  obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType failedField
  have cleanupFrame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ typed trivial
  have cleanedField : readAttribute cleaned.heap (.reference self) "rejected_ops" = some (.integer rejected) := by
    simpa only [readAttribute,cleanupFrame] using failedField
  have restoredField := sourceUfInsertionRestore_counterFrame cleanedField restore
  obtain ⟨actual,actualRead,finalRead⟩ := (sourceUfRejectReturn_counterAndCompletion finish).2
  have same : actual = rejected := Value.integer.inj (Option.some.inj (actualRead.symm.trans restoredField))
  exact ⟨by simpa only [same] using finalRead,(sourceUfRejectReturn_counterAndCompletion finish).1⟩

end LNF.Reducible.DfsD3

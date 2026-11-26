import LNF.Reducible.SourceUfInsertionReject
import LNF.Reducible.SourceUfInsertionGraphFields
import LNF.Reducible.SourceUfCandidateDfsArguments

/-! Both graph receivers at actual explicit rejection cleanup and FINAL heap. -/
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



def UfInsertionRejectReceiverCalls (self successors predecessors tuple : Nat)
    (x y : Int) (hadSucc hadPred error : Bool) (final : OwnedHeap) (completion : UfRejectCompletion) : Prop :=
  ∃ (entry cleaned restored middle : OwnedHeap) (childRows intervalRows : List UfSavedRow),
    SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred entry cleaned ∧
    readAttribute entry.heap (.reference self) "succ" = some (.reference successors) ∧
    SourceUfRejectDiscardRun successors x y hadSucc entry middle ∧
    readAttribute middle.heap (.reference self) "pred" = some (.reference predecessors) ∧
    SourceUfRejectDiscardRun predecessors y x hadPred middle cleaned ∧
    SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored ∧
    SourceUfRejectReturnRun self error restored final completion ∧
    readAttribute final.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute final.heap (.reference self) "pred" = some (.reference predecessors)

private theorem tail_receivers {entry cleaned restored final : OwnedHeap}
    {self successors predecessors tuple : Nat} {x y : Int} {hadSucc hadPred error : Bool}
    {completion : UfRejectCompletion} {childRows intervalRows : List UfSavedRow}
    (succField : readAttribute entry.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute entry.heap (.reference self) "pred" = some (.reference predecessors))
    (cleanup : SourceUfRejectGraphCleanupRun successors predecessors x y hadSucc hadPred entry cleaned)
    (restore : SourceUfInsertionRestoreRun self tuple childRows intervalRows cleaned restored)
    (finish : SourceUfRejectReturnRun self error restored final completion) :
    UfInsertionRejectReceiverCalls self successors predecessors tuple x y hadSucc hadPred error final completion := by
  obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType succField
  have frame := (sourceUfRejectGraphCleanup_frames cleanup).2 _ _ typed trivial
  have cleanSucc : readAttribute cleaned.heap (.reference self) "succ" = some (.reference successors) := by
    simpa only [readAttribute,frame] using succField
  have cleanPred : readAttribute cleaned.heap (.reference self) "pred" = some (.reference predecessors) := by
    simpa only [readAttribute,frame] using predField
  have restoredSucc := sourceUfInsertionRestore_graphPointerFrame (Or.inl rfl) cleanSucc restore
  have restoredPred := sourceUfInsertionRestore_graphPointerFrame (Or.inr rfl) cleanPred restore
  have finalSucc := ((sourceUfRejectReturn_frames finish).2.2.1 self "succ" (by decide)).trans restoredSucc
  have finalPred := ((sourceUfRejectReturn_frames finish).2.2.1 self "pred" (by decide)).trans restoredPred
  obtain ⟨middle,succRead,first,predRead,second⟩ := sourceUfRejectCleanup_graphReceiverEvaluations succField predField cleanup
  exact ⟨entry,cleaned,restored,middle,childRows,intervalRows,cleanup,succRead,first,predRead,second,restore,finish,finalSucc,finalPred⟩

private theorem fallback_fields {before entered failed : OwnedHeap} {layout : TreeConstructorLayout}
    {self successors predecessors sources allsources stack visited intervals reverse parents types lp forest token : Nat}
    {count : Int}
    (live : StorageLive before) (registry : GraphCellRegistry before successors)
    (owned : before.owners self = some (.privateStorage token))
    (succField : readAttribute before.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute before.heap (.reference self) "pred" = some (.reference predecessors))
    (increment : ownedTreeAttributeAssign before self "fallback_ops" (.integer (count+1)) = some entered)
    (failure : SourceUfFallbackFailureRun layout self successors predecessors sources allsources stack visited
      intervals reverse parents types lp forest none entered failed) :
    readAttribute failed.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute failed.heap (.reference self) "pred" = some (.reference predecessors) := by
  have enteredOwned : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners increment] using owned
  have newLive := ownedTreeAttributeAssign_live live increment
  have newRegistry := assign_graph registry increment
  exact ⟨(sourceUfFallbackFailure_callerNamedFieldFrame newLive newRegistry enteredOwned
    (by decide) (by decide) (by decide) failure).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "succ" ≠ "fallback_ops") increment).trans succField),
    (sourceUfFallbackFailure_callerNamedFieldFrame newLive newRegistry enteredOwned
      (by decide) (by decide) (by decide) failure).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "pred" ≠ "fallback_ops") increment).trans predField)⟩

theorem sourceUfInsertionReject_branchReceiverCalls {probed final : OwnedHeap}
    {layout : TreeConstructorLayout} {sources allsources stack visited intervals reverse parents types lp forest : Nat}
    {self successors predecessors token : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {x y : Int} {hadSucc hadPred error : Bool} {completion : UfRejectCompletion}
    (storage : CallerGraphStorage probed targets.tree targets.children targets.intervals targets.reverse successors predecessors)
    (owned : probed.owners self = some (.privateStorage token))
    (succField : readAttribute probed.heap (.reference self) "succ" = some (.reference successors))
    (predField : readAttribute probed.heap (.reference self) "pred" = some (.reference predecessors))
    (branch : SourceUfInsertionRejectRun layout self successors predecessors targets saved
      sources allsources stack visited intervals reverse parents types lp forest
      x y hadSucc hadPred error probed final completion) :
    UfInsertionRejectReceiverCalls self successors predecessors saved.tuple x y hadSucc hadPred error final completion := by
  cases branch with
  | tree run =>
    cases run with
    | caught nonSelf tree parent counter increment costRead failure cleanup restore finish =>
      have fields := fallback_fields storage.core.live storage.successors owned succField predField increment failure
      exact tail_receivers fields.1 fields.2 cleanup restore finish
  | header run =>
    cases run with
    | header different tree parentRead nonTree intervalRead back headerRead nonzero established ancestor cleanup restore finish =>
      exact tail_receivers succField predField cleanup restore finish
  | escape run =>
    cases run with
    | escape dry cleanup restore finish =>
      exact tail_receivers
        (sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") succField dry)
        (sourceUfDryCall_namedField (by decide : "pred" ≠ "parent") predField dry) cleanup restore finish
  | foreign run =>
    cases run with
    | caught dry counter increment costRead failure cleanup restore finish =>
      have dryStorage := sourceUfDryCall_storage storage.core.live storage.core.fields dry
      have dryRegistry := (sourceUfDryCall_graphRegistry storage.successors dry).1
      have fields := fallback_fields dryStorage.1 dryRegistry (dryStorage.2.2 _ _ owned)
        (sourceUfDryCall_namedField (by decide : "succ" ≠ "parent") succField dry)
        (sourceUfDryCall_namedField (by decide : "pred" ≠ "parent") predField dry) increment failure
      exact tail_receivers fields.1 fields.2 cleanup restore finish

end LNF.Reducible.DfsD3

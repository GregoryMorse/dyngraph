module

import LNF.Reducible.SourceCallerInsertionPreAddOperands
public import LNF.Reducible.SourceDfsRestoredOuterGraph
import LNF.Reducible.SourceDfsCaptureRestoreCurrentMemory

public section

/-! Native add/restore/withdraw cancellation with explicit BEFORE absence.
The graph payload frame is a local composition input; the caller source root
below derives it from actual capture, insertion and restore executions. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInsertionRollback_graphMembership
    {before inserted restored after : OwnedHeap} {tree children intervals reverse succ pred successor predecessor : Nat}
    {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (successorRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) y = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) x = some false)
    (insert : SourceCallerEdgeRun .add succ pred x y before inserted)
    (frame : GraphPayloadFrame inserted restored)
    (current : CallerGraphStorage restored tree children intervals reverse succ pred)
    (withdraw : SourceCallerEdgeRun .remove succ pred x y restored after) :
    ∀ address, before.owners address = some graphSuccessorRole →
      nativeSetMembers after.heap address = nativeSetMembers before.heap address := by
  have insertedStorage := sourceCallerEdgeRun_storage storage insert
  obtain ⟨succEntries,succOrder,succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries,predOrder,predTyped⟩ := storage.predecessors.typed
  have insertSucc := sourceCallerEdgeRun_dictionaryFrame succTyped insert
  have insertPred := sourceCallerEdgeRun_dictionaryFrame predTyped insert
  have restoredSucc := (frame _ _ insertedStorage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have restoredPred := (frame _ _ insertedStorage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
  have currentSucc : readSubscript restored.heap (.reference succ) (.integer x) = some (.reference successor) := by
    simpa only [readSubscript,restoredSucc,insertSucc] using successorRead
  have currentPred : readSubscript restored.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
    simpa only [readSubscript,restoredPred,insertPred] using predecessorRead
  have insertedMembership := sourceCallerEdgeRun_membership storage successorRead predecessorRead insert
  have finalMembership := sourceCallerEdgeRun_membership current currentSucc currentPred (sourceCallerEdgeRemove_asDiscard withdraw)
  have cancelled := nativeGraphSetUpdate_add_discard_cancel
    (previous := nativeSetMembers before.heap) (successor := successor) (predecessor := predecessor) (x := x) (y := y)
    (by simp [nativeSetMembers,successorAbsent]) (by simp [nativeSetMembers,predecessorAbsent])
  rw [← insertedMembership] at cancelled
  intro address owned
  have insertedOwned : inserted.owners address = some graphSuccessorRole := by
    rw [sourceCallerEdgeRun_owners insert]
    exact owned
  have heapFrame := (frame address graphSuccessorRole insertedOwned (by simp [GraphPayloadRegion,graphSuccessorRole])).1
  have atAddress : nativeSetMembers restored.heap address = nativeSetMembers inserted.heap address := by
    funext candidate
    simp only [nativeSetMembers,nativeIntSetContains,heapFrame]
  have replacement : nativeGraphSetUpdate .discard predecessor x
      (nativeGraphSetUpdate .discard successor y (nativeSetMembers restored.heap)) address =
      nativeGraphSetUpdate .discard predecessor x
      (nativeGraphSetUpdate .discard successor y (nativeSetMembers inserted.heap)) address := by
    funext candidate
    simp only [nativeGraphSetUpdate]
    rw [atAddress]
  exact (congrArg (fun membership => membership address) finalMembership).trans
    (replacement.trans (congrArg (fun membership => membership address) cancelled))

end LNF.Reducible.DfsD3

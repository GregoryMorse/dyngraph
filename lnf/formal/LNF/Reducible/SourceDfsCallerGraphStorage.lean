module

public import LNF.Reducible.SourceDfsSnapshotGraphPayload

public section

/-! Current BOTH graph dictionaries, transported through actual operations.
    This is ordinary BEFORE storage, not a future caller/output certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure CallerGraphStorage (state : OwnedHeap) (tree children intervals reverse succ pred : Nat) : Prop where
  core : BackendStorageCore state tree children intervals reverse
  successors : GraphCellRegistry state succ
  predecessors : GraphCellRegistry state pred

theorem callerGraphStorage_successors {state : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage state tree children intervals reverse succ pred) :
    MaintainedBackendStorage state tree children intervals reverse succ := ⟨storage.core, storage.successors⟩

theorem callerGraphStorage_predecessors {state : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    (storage : CallerGraphStorage state tree children intervals reverse succ pred) :
    MaintainedBackendStorage state tree children intervals reverse pred := ⟨storage.core, storage.predecessors⟩

theorem callerGraphStorage_mutation {before after : OwnedHeap} {tree children intervals reverse succ pred dictionary : Nat}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (selected : dictionary = succ ∨ dictionary = pred)
    (run : SourceGraphMutationRun dictionary before after) :
    CallerGraphStorage after tree children intervals reverse succ pred := by
  have current : MaintainedBackendStorage before tree children intervals reverse dictionary := by
    rcases selected with same | same
    · subst dictionary
      exact callerGraphStorage_successors storage
    · subst dictionary
      exact callerGraphStorage_predecessors storage
  exact ⟨(sourceGraphMutation_maintained current run).core,
    sourceGraphMutation_otherRegistry storage.core.live storage.successors run,
    sourceGraphMutation_otherRegistry storage.core.live storage.predecessors run⟩

inductive SourceCallerEdgeRun (method : NativeGraphSetMethod) (succ pred : Nat) (x y : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | edit {middle after : Heap} {successor predecessor : Value}
      (successorRead : readSubscript before.heap (.reference succ) (.integer x) = some successor)
      (successorCall : SourceNativeGraphSetRun method before.heap successor y middle)
      (predecessorRead : readSubscript middle (.reference pred) (.integer y) = some predecessor)
      (predecessorCall : SourceNativeGraphSetRun method middle predecessor x after) :
      SourceCallerEdgeRun method succ pred x y before ⟨after, before.owners⟩

theorem sourceCallerEdgeRun_storage {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    CallerGraphStorage after tree children intervals reverse succ pred := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have current := callerGraphStorage_mutation storage (Or.inl rfl) (.successor successorRead successorCall)
    exact callerGraphStorage_mutation current (Or.inr rfl) (.successor predecessorRead predecessorCall)

theorem sourceCallerEdgeRun_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerEdgeRun method succ pred x y before after) : SnapshotPayloadFrame before after := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have firstRun : SourceGraphMutationRun succ before _ := .successor successorRead successorCall
    have first := sourceGraphMutation_snapshotFrame storage.core.live storage.successors firstRun
    have current := callerGraphStorage_mutation storage (Or.inl rfl) firstRun
    have second := sourceGraphMutation_snapshotFrame current.core.live current.predecessors (.successor predecessorRead predecessorCall)
    exact snapshotPayloadFrame_trans first second

theorem sourceCallerEdgeRun_snapshotContents {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := sourceCallerEdgeRun_snapshotFrame storage run
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

theorem sourceNativeGraphSetRun_dictionaryFrame {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Value} {value : Int} {dictionary : Nat} {entries : Int → Option Value} {order : List Int}
    (typed : heap dictionary = some (.dictionary entries order))
    (run : SourceNativeGraphSetRun method heap receiver value after) : after dictionary = heap dictionary := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]
  · exact setMutation_dictionary mutation typed

theorem sourceCallerEdgeRun_dictionaryFrame {before after : OwnedHeap} {method : NativeGraphSetMethod}
    {succ pred dictionary : Nat} {x y : Int} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap dictionary = some (.dictionary entries order))
    (run : SourceCallerEdgeRun method succ pred x y before after) : after.heap dictionary = before.heap dictionary := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have first := sourceNativeGraphSetRun_dictionaryFrame typed successorCall
    exact (sourceNativeGraphSetRun_dictionaryFrame (first.trans typed) predecessorCall).trans first

theorem sourceCallerEdgeRun_currentReceivers {before after : OwnedHeap} {tree children intervals reverse succ pred : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    ∃ successor predecessor middle,
      readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor) ∧
      readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor) ∧
      before.owners successor = some graphSuccessorRole ∧ before.owners predecessor = some graphSuccessorRole ∧
      SourceNativeGraphSetRun method before.heap (.reference successor) y middle ∧
      SourceNativeGraphSetRun method middle (.reference predecessor) x after.heap := by
  cases run with
  | @edit middle afterHeap successorValue predecessorValue successorRead successorCall predecessorRead predecessorCall =>
    obtain ⟨successor, values, successorReference, successorOwned, successorTyped⟩ := storage.successors.cells _ _ successorRead
    obtain ⟨predEntries, predOrder, predTyped⟩ := storage.predecessors.typed
    have predFrame := sourceNativeGraphSetRun_dictionaryFrame predTyped successorCall
    have original : readSubscript before.heap (.reference pred) (.integer y) = some predecessorValue := by
      simpa only [readSubscript, predFrame] using predecessorRead
    obtain ⟨predecessor, contents, predecessorReference, predecessorOwned, predecessorTyped⟩ := storage.predecessors.cells _ _ original
    rw [successorReference] at successorRead successorCall
    rw [predecessorReference] at original predecessorCall
    exact ⟨successor, predecessor, _, successorRead, original, successorOwned, predecessorOwned, successorCall, predecessorCall⟩

end LNF.Reducible.DfsD3

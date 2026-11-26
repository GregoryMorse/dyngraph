module

public import LNF.Reducible.SourceDfsCallerGraphStorage

public section

/-! Whole heap set-membership effects of the literal succ[x]/pred[y] edit.
    Rollback proves memberships and dictionary identities/order, not native
    set enumeration order or a complete caller/probe execution. Aliased set
    receivers are permitted; the ordinary before edge guards are explicit. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def nativeSetMembers (heap : Heap) (address : Nat) (candidate : Int) : Prop :=
  nativeIntSetContains heap (.reference address) candidate = some true

@[expose] def nativeGraphSetUpdate (method : NativeGraphSetMethod) (receiver : Nat) (value : Int)
    (previous : Nat → Int → Prop) (address : Nat) (candidate : Int) : Prop :=
  if address = receiver then
    if method = .add then candidate = value ∨ previous address candidate
    else candidate ≠ value ∧ previous address candidate
  else previous address candidate

theorem sourceNativeGraphSetRun_addressFrame {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver address : Nat} {value : Int} (different : address ≠ receiver)
    (run : SourceNativeGraphSetRun method heap (.reference receiver) value after) : after address = heap address := by
  cases run with
  | addPresent => rfl
  | addFresh => exact replaceObject_other _ _ _ _ different
  | removePresent => exact replaceObject_other _ _ _ _ different
  | discardAbsent => rfl
  | discardPresent => exact replaceObject_other _ _ _ _ different

theorem sourceNativeGraphSetRun_allMembership {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Nat} {value : Int}
    (run : SourceNativeGraphSetRun method heap (.reference receiver) value after) :
    nativeSetMembers after = nativeGraphSetUpdate method receiver value (nativeSetMembers heap) := by
  funext address candidate
  apply propext
  by_cases same : address = receiver
  · subst address
    obtain ⟨actual, previous, current, reference, previousTyped, currentTyped, previousUnique, currentUnique, members⟩ :=
      sourceNativeGraphSetRun_membership run
    have equal : receiver = actual := Value.reference.inj reference
    subst actual
    simpa [nativeSetMembers, nativeGraphSetUpdate, nativeIntSetContains, previousTyped, currentTyped] using members candidate
  · have frame := sourceNativeGraphSetRun_addressFrame same run
    simp [nativeSetMembers, nativeGraphSetUpdate, same, nativeIntSetContains, frame]

theorem nativeGraphSetUpdate_add_discard_cancel {previous : Nat → Int → Prop} {successor predecessor : Nat} {x y : Int}
    (successorAbsent : ¬ previous successor y) (predecessorAbsent : ¬ previous predecessor x) :
    nativeGraphSetUpdate .discard predecessor x
      (nativeGraphSetUpdate .discard successor y
        (nativeGraphSetUpdate .add predecessor x (nativeGraphSetUpdate .add successor y previous))) = previous := by
  funext address candidate
  apply propext
  by_cases first : address = successor <;> by_cases second : address = predecessor <;>
    by_cases source : candidate = x <;> by_cases target : candidate = y <;>
    simp_all [nativeGraphSetUpdate]

theorem nativeGraphSetUpdate_remove_add_cancel {previous : Nat → Int → Prop} {successor predecessor : Nat} {x y : Int}
    (successorPresent : previous successor y) (predecessorPresent : previous predecessor x) :
    nativeGraphSetUpdate .add predecessor x
      (nativeGraphSetUpdate .add successor y
        (nativeGraphSetUpdate .remove predecessor x (nativeGraphSetUpdate .remove successor y previous))) = previous := by
  funext address candidate
  apply propext
  by_cases first : address = successor <;> by_cases second : address = predecessor <;>
    by_cases source : candidate = x <;> by_cases target : candidate = y <;>
    simp_all [nativeGraphSetUpdate]

theorem sourceCallerEdgeRun_membership {before after : OwnedHeap} {tree children intervals reverse succ pred successor predecessor : Nat}
    {method : NativeGraphSetMethod} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (successorRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (run : SourceCallerEdgeRun method succ pred x y before after) :
    nativeSetMembers after.heap = nativeGraphSetUpdate method predecessor x
      (nativeGraphSetUpdate method successor y (nativeSetMembers before.heap)) := by
  cases run with
  | @edit middle afterHeap successorValue predecessorValue firstRead firstCall secondRead secondCall =>
    have firstReference : successorValue = .reference successor := Option.some.inj (firstRead.symm.trans successorRead)
    obtain ⟨entries, order, typed⟩ := storage.predecessors.typed
    have frame := sourceNativeGraphSetRun_dictionaryFrame typed firstCall
    have original : readSubscript before.heap (.reference pred) (.integer y) = some predecessorValue := by
      simpa only [readSubscript, frame] using secondRead
    have secondReference : predecessorValue = .reference predecessor := Option.some.inj (original.symm.trans predecessorRead)
    rw [firstReference] at firstCall
    rw [secondReference] at secondCall
    rw [sourceNativeGraphSetRun_allMembership secondCall, sourceNativeGraphSetRun_allMembership firstCall]

theorem sourceCallerEdge_add_discard_membership {before inserted after : OwnedHeap}
    {tree children intervals reverse succ pred successor predecessor : Nat} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (successorRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) y = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) x = some false)
    (insert : SourceCallerEdgeRun .add succ pred x y before inserted)
    (withdraw : SourceCallerEdgeRun .discard succ pred x y inserted after) : nativeSetMembers after.heap = nativeSetMembers before.heap := by
  have current := sourceCallerEdgeRun_storage storage insert
  obtain ⟨succEntries, succOrder, succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries, predOrder, predTyped⟩ := storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame succTyped insert
  have predFrame := sourceCallerEdgeRun_dictionaryFrame predTyped insert
  have currentSucc : readSubscript inserted.heap (.reference succ) (.integer x) = some (.reference successor) := by
    simpa only [readSubscript, succFrame] using successorRead
  have currentPred : readSubscript inserted.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
    simpa only [readSubscript, predFrame] using predecessorRead
  rw [sourceCallerEdgeRun_membership current currentSucc currentPred withdraw,
    sourceCallerEdgeRun_membership storage successorRead predecessorRead insert]
  exact nativeGraphSetUpdate_add_discard_cancel
    (by simp [nativeSetMembers, successorAbsent]) (by simp [nativeSetMembers, predecessorAbsent])

theorem sourceCallerEdge_remove_add_membership {before deleted after : OwnedHeap}
    {tree children intervals reverse succ pred successor predecessor : Nat} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (successorRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (successorPresent : nativeIntSetContains before.heap (.reference successor) y = some true)
    (predecessorPresent : nativeIntSetContains before.heap (.reference predecessor) x = some true)
    (remove : SourceCallerEdgeRun .remove succ pred x y before deleted)
    (reinsert : SourceCallerEdgeRun .add succ pred x y deleted after) : nativeSetMembers after.heap = nativeSetMembers before.heap := by
  have current := sourceCallerEdgeRun_storage storage remove
  obtain ⟨succEntries, succOrder, succTyped⟩ := storage.successors.typed
  obtain ⟨predEntries, predOrder, predTyped⟩ := storage.predecessors.typed
  have succFrame := sourceCallerEdgeRun_dictionaryFrame succTyped remove
  have predFrame := sourceCallerEdgeRun_dictionaryFrame predTyped remove
  have currentSucc : readSubscript deleted.heap (.reference succ) (.integer x) = some (.reference successor) := by
    simpa only [readSubscript, succFrame] using successorRead
  have currentPred : readSubscript deleted.heap (.reference pred) (.integer y) = some (.reference predecessor) := by
    simpa only [readSubscript, predFrame] using predecessorRead
  rw [sourceCallerEdgeRun_membership current currentSucc currentPred reinsert,
    sourceCallerEdgeRun_membership storage successorRead predecessorRead remove]
  exact nativeGraphSetUpdate_remove_add_cancel successorPresent predecessorPresent

theorem sourceCallerEdgeRemove_asDiscard {before after : OwnedHeap} {succ pred : Nat} {x y : Int}
    (run : SourceCallerEdgeRun .remove succ pred x y before after) : SourceCallerEdgeRun .discard succ pred x y before after := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have first := successorCall
    have second := predecessorCall
    cases first with
    | removePresent typed unique present enumeration =>
      cases second with
      | removePresent typed' unique' present' enumeration' =>
        exact .edit successorRead (.discardPresent typed unique present enumeration)
          predecessorRead (.discardPresent typed' unique' present' enumeration')

theorem sourceCallerEdge_add_remove_membership {before inserted after : OwnedHeap}
    {tree children intervals reverse succ pred successor predecessor : Nat} {x y : Int}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (successorRead : readSubscript before.heap (.reference succ) (.integer x) = some (.reference successor))
    (predecessorRead : readSubscript before.heap (.reference pred) (.integer y) = some (.reference predecessor))
    (successorAbsent : nativeIntSetContains before.heap (.reference successor) y = some false)
    (predecessorAbsent : nativeIntSetContains before.heap (.reference predecessor) x = some false)
    (insert : SourceCallerEdgeRun .add succ pred x y before inserted)
    (withdraw : SourceCallerEdgeRun .remove succ pred x y inserted after) : nativeSetMembers after.heap = nativeSetMembers before.heap :=
  sourceCallerEdge_add_discard_membership storage successorRead predecessorRead successorAbsent predecessorAbsent insert
    (sourceCallerEdgeRemove_asDiscard withdraw)

end LNF.Reducible.DfsD3

module

public import LNF.Reducible.SourceDeletionDecodedNextCandidate

public section

/-! Exact first/index+1 ordered insertion outputs and current child memory.
    Insertion positions follow actual list.index reads; no AFTER list certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def insertedValues (values : List Value) (value : Value) (index : Nat) : List Value :=
  values.take index ++ [value] ++ values.drop index

theorem insertedValues_perm_append (values : List Value) (value : Value) (index : Nat) :
    (insertedValues values value index).Perm (values ++ [value]) := by
  have proof := List.Perm.append_left (values.take index) (List.perm_append_comm (l₁ := [value]) (l₂ := values.drop index))
  simpa only [insertedValues,← List.append_assoc,List.take_append_drop] using proof

theorem insertedValues_erase_perm (values : List Value) (value : Value) (index : Nat) (member : value ∈ values) :
    (insertedValues (values.erase value) value index).Perm values := by
  have rotated : (values.erase value ++ [value]).Perm (value :: values.erase value) := by
    simpa using (List.perm_append_comm (l₁ := values.erase value) (l₂ := [value]))
  exact (insertedValues_perm_append _ _ _).trans (rotated.trans (List.perm_cons_erase member).symm)

@[expose] def OrderedTreeIndex (heap : Heap) (receiver : Value) (method : OrderedTreeInsertion) (index : Nat) : Prop :=
  match method with
  | .first => index = 0
  | .after previous => ∃ found, arrayFirstIndex heap receiver (.integer previous) = some found ∧ index = found + 1

theorem arrayInsertAt_beforeType {heap after : Heap} {address index : Nat} {value : Value}
    (run : arrayInsertAt heap (.reference address) index value = some after) : ∃ values, heap address = some (.array values) := by
  cases typed : heap address <;> simp [arrayInsertAt,typed] at run
  rename_i object
  cases object <;> try simp at run
  exact ⟨_,rfl⟩

theorem arrayInsertAt_result {heap after : Heap} {address index : Nat} {values : List Value} {value : Value}
    (typed : heap address = some (.array values))
    (run : arrayInsertAt heap (.reference address) index value = some after) :
    after = replaceObject heap address (.array (insertedValues values value index)) := by
  simpa [arrayInsertAt,typed,insertedValues] using run.symm

theorem orderedTreeInsert_beforeType {heap after : Heap} {address : Nat} {method : OrderedTreeInsertion} {target : Int}
    (run : orderedTreeInsert heap (.reference address) method target = some after) : ∃ values, heap address = some (.array values) := by
  cases method with
  | first => exact arrayInsertAt_beforeType run
  | after previous =>
    cases found : arrayFirstIndex heap (.reference address) (.integer previous) <;> simp [orderedTreeInsert,found] at run
    exact arrayInsertAt_beforeType run

theorem orderedTreeInsert_result {heap after : Heap} {address : Nat} {values : List Value} {method : OrderedTreeInsertion} {target : Int}
    (typed : heap address = some (.array values))
    (run : orderedTreeInsert heap (.reference address) method target = some after) :
    ∃ index, OrderedTreeIndex heap (.reference address) method index ∧
      after = replaceObject heap address (.array (insertedValues values (.integer target) index)) := by
  cases method with
  | first => exact ⟨0,rfl,arrayInsertAt_result typed run⟩
  | after previous =>
    cases found : arrayFirstIndex heap (.reference address) (.integer previous) with
    | none => simp [orderedTreeInsert,found] at run
    | some index =>
      have actual : arrayInsertAt heap (.reference address) (index + 1) (.integer target) = some after := by simpa [orderedTreeInsert,found] using run
      exact ⟨index + 1,⟨index,found,rfl⟩,arrayInsertAt_result typed actual⟩

theorem childMemory_afterOrderedInsert [DecidableEq N] {owners : StorageOwners} {heap after : Heap} {layout : ChildLayout N}
    {children : N → List Value} {method : OrderedTreeInsertion} {target : Int}
    (memory : ChildMemory owners heap layout children) (node : N)
    (run : orderedTreeInsert heap (.reference (layout.cell node)) method target = some after) :
    ∃ index, OrderedTreeIndex heap (.reference (layout.cell node)) method index ∧
      ChildMemory owners after layout (changedChildren children node (insertedValues (children node) (.integer target) index)) := by
  obtain ⟨index,observed,result⟩ := orderedTreeInsert_result (memory.arrays node) run
  exact ⟨index,observed,childMemory_afterCell memory node _ result⟩

theorem childMemory_afterRootOrderedInsert {owners : StorageOwners} {heap after : Heap} {layout : ChildLayout N}
    {children : N → List Value} {address : Nat} {method : OrderedTreeInsertion} {target : Int}
    (memory : ChildMemory owners heap layout children) (owned : owners address = some .rootChildren)
    (run : orderedTreeInsert heap (.reference address) method target = some after) : ChildMemory owners after layout children := by
  obtain ⟨values,typed⟩ := orderedTreeInsert_beforeType run
  obtain ⟨index,observed,result⟩ := orderedTreeInsert_result typed run
  exact childMemory_afterForeignArray memory owned (by intro node impossible; cases impossible) typed result

end LNF.Reducible.DfsD3

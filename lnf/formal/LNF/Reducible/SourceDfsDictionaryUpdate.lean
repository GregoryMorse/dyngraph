module

public import LNF.Reducible.SourceDfsConstructorOuter

public section

/-! Normal native integer-key dictionary update. Source and target are read on
    the SAME heap; source entries overwrite and new keys append in source order.
    The ordinary dictionary representation uses its actual finite key order.
    No desirable target output or snapshot correspondence is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def dictionaryOverlay (old source : Int → Option Value) : Int → Option Value :=
  fun key => match source key with | some value => some value | none => old key

@[expose] def dictionaryUpdate (heap : Heap) (target source : Value) : Option Heap :=
  match target, source with
  | .reference targetAddress, .reference sourceAddress =>
    match heap targetAddress, heap sourceAddress with
    | some (.dictionary old order), some (.dictionary entries sourceOrder) =>
      some (replaceObject heap targetAddress (.dictionary (dictionaryOverlay old entries)
        (order ++ sourceOrder.filter (fun key => decide (old key = none)))))
    | _, _ => none
  | _, _ => none

theorem dictionaryUpdate_result {heap after : Heap} {target source : Nat}
    {old entries : Int → Option Value} {order sourceOrder : List Int}
    (targetRead : heap target = some (.dictionary old order))
    (sourceRead : heap source = some (.dictionary entries sourceOrder))
    (run : dictionaryUpdate heap (.reference target) (.reference source) = some after) :
    after = replaceObject heap target (.dictionary (dictionaryOverlay old entries)
      (order ++ sourceOrder.filter (fun key => decide (old key = none)))) := by
  simpa [dictionaryUpdate, targetRead, sourceRead] using run.symm

theorem dictionaryUpdate_dictionaryMutation {heap after : Heap} {target source : Value}
    (run : dictionaryUpdate heap target source = some after) : DictionaryMutation heap after := by
  cases target <;> simp [dictionaryUpdate] at run
  rename_i targetAddress
  cases source <;> simp [dictionaryUpdate] at run
  rename_i sourceAddress
  cases typed : heap targetAddress <;> simp [typed] at run
  rename_i object
  cases object <;> try simp at run
  cases sourceTyped : heap sourceAddress <;> simp [sourceTyped] at run
  rename_i sourceObject
  cases sourceObject <;> try simp at run
  rw [← run]
  exact .change typed

theorem dictionaryUpdate_empty {heap after : Heap} {target source : Nat}
    {entries : Int → Option Value} {order : List Int}
    (targetRead : heap target = some (.dictionary (fun _ => none) []))
    (sourceRead : heap source = some (.dictionary entries order))
    (run : dictionaryUpdate heap (.reference target) (.reference source) = some after) :
    after target = some (.dictionary entries order) := by
  rw [dictionaryUpdate_result targetRead sourceRead run]
  have equal : dictionaryOverlay (fun _ => none) entries = entries := by
    funext key
    cases read : entries key <;> simp [dictionaryOverlay, read]
  simp [replaceObject, equal]

theorem dictionaryUpdate_roleFrame {before : OwnedHeap} {after : Heap} {target source : Nat}
    {old entries : Int → Option Value} {order sourceOrder : List Int} {role : StorageRole}
    (targetRead : before.heap target = some (.dictionary old order))
    (sourceRead : before.heap source = some (.dictionary entries sourceOrder))
    (owned : before.owners target = some role)
    (run : dictionaryUpdate before.heap (.reference target) (.reference source) = some after) :
    RoleHeapFrame before.owners before.heap after role := by
  rw [dictionaryUpdate_result targetRead sourceRead run]
  exact replaceOwned_roleFrame _ owned

theorem dictionaryUpdate_arrayFrame {heap after : Heap} {target source : Value} {address : Nat} {values : List Value}
    (typed : heap address = some (.array values))
    (run : dictionaryUpdate heap target source = some after) : after address = heap address := by
  cases dictionaryUpdate_dictionaryMutation run with
  | @change dictionary entries next order nextOrder actual =>
    apply replaceObject_other
    intro same
    rw [same, actual] at typed
    cases typed

structure ArrayCellRegistry (state : OwnedHeap) (dictionary : Nat) (family : Int → StorageRole) : Prop where
  typed : ∃ entries order, state.heap dictionary = some (.dictionary entries order)
  cells : ∀ key value, readSubscript state.heap (.reference dictionary) (.integer key) = some value →
    ∃ address values, value = .reference address ∧ state.owners address = some (family key) ∧
      state.heap address = some (.array values)

theorem arrayCellRegistry_empty {before after : OwnedHeap} {dictionary : Nat} {role : StorageRole} {family : Int → StorageRole}
    (run : allocateOwned before dictionary role (.dictionary (fun _ => none) []) = some after) :
    ArrayCellRegistry after dictionary family := by
  have typed := (allocateOwned_new_role run).2
  refine ⟨⟨(fun _ => none), [], typed⟩, ?_⟩
  intro key value read
  simp [readSubscript, typed] at read

theorem arrayCellRegistry_allocate {before after : OwnedHeap} {dictionary address : Nat} {role : StorageRole}
    {family : Int → StorageRole} {object : Object} (live : StorageLive before)
    (registry : ArrayCellRegistry before dictionary family)
    (run : allocateOwned before address role object = some after) : ArrayCellRegistry after dictionary family := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have dictFrame := allocateOwned_existingObjects run _ _ typed
  refine ⟨⟨entries, order, dictFrame.trans typed⟩, ?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, dictFrame] using read
  obtain ⟨cell, values, reference, owned, array⟩ := registry.cells key value beforeRead
  have frame := allocateOwned_old_frame live owned run
  exact ⟨cell, values, reference, frame.2.trans owned, frame.1.trans array⟩

theorem arrayCellRegistry_store {before : OwnedHeap} {after : Heap} {dictionary address : Nat} {key : Int}
    {family : Int → StorageRole} {values : List Value} (registry : ArrayCellRegistry before dictionary family)
    (owned : before.owners address = some (family key)) (array : before.heap address = some (.array values))
    (run : dictionaryWrite before.heap (.reference dictionary) key (.reference address) = some after) :
    ArrayCellRegistry ⟨after, before.owners⟩ dictionary family := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have target := dictionaryWrite_dictionary _ _ _ _ _ _ _ typed run
  refine ⟨⟨_, _, target⟩, ?_⟩
  intro current value read
  have lookup : (if current = key then some (.reference address) else entries current) = some value := by
    simpa only [readSubscript, target] using read
  by_cases same : current = key
  · have equal : .reference address = value := by simpa [same] using lookup
    exact ⟨address, values, equal.symm, by simpa [same] using owned,
      (dictionaryWrite_array_frame array run).trans array⟩
  · have beforeRead : readSubscript before.heap (.reference dictionary) (.integer current) = some value := by
      simpa [readSubscript, typed, same] using lookup
    obtain ⟨cell, contents, reference, cellOwner, cellRead⟩ := registry.cells current value beforeRead
    exact ⟨cell, contents, reference, cellOwner, (dictionaryWrite_array_frame cellRead run).trans cellRead⟩

theorem arrayCellRegistry_copyStore {before after : OwnedHeap} {dictionary address : Nat} {key : Int}
    {family : Int → StorageRole} {source : Value} (live : StorageLive before)
    (registry : ArrayCellRegistry before dictionary family)
    (run : OwnedArrayCopyStoreRun before source (.reference dictionary) key address (family key) after) :
    ArrayCellRegistry after dictionary family := by
  cases run with
  | copy reference read allocate assign =>
    have next := arrayCellRegistry_allocate live registry allocate
    exact arrayCellRegistry_store next (allocateOwned_new_role allocate).1 (allocateOwned_new_role allocate).2 assign

end LNF.Reducible.DfsD3

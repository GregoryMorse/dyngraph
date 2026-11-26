module

public import LNF.Reducible.SourceDfsTreeHeapWalk

public section

/-! Ordinary source dictionary/list mutation on the existing shared heap.
    Each result is constructed by the operation; no after-state certificate
    occurs in a rule. Python list.remove erases the first equal element.
    Dictionary writes preserve existing key order and append only a new key.
    Array writes frame dictionaries and Tree attributes by their actual types,
    with no supplied address-separation assumption. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsD3

@[expose] def replaceObject (heap : Heap) (address : Nat) (object : Object) : Heap :=
  fun location => if location = address then some object else heap location

@[expose] def dictionaryWrite (heap : Heap) (receiver : Value) (key : Int) (value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.dictionary entries order) =>
      let nextOrder := if entries key = none then order ++ [key] else order
      some (replaceObject heap address
        (.dictionary (fun index => if index = key then some value else entries index) nextOrder))
    | _ => none
  | _ => none

@[expose] def arrayAppend (heap : Heap) (receiver value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array entries) => some (replaceObject heap address (.array (entries ++ [value])))
    | _ => none
  | _ => none

@[expose] def arrayRemove (heap : Heap) (receiver value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array entries) =>
      if value ∈ entries then some (replaceObject heap address (.array (entries.erase value))) else none
    | _ => none
  | _ => none

@[expose] def arrayContains (heap : Heap) (receiver value : Value) : Option Bool :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array entries) => some (decide (value ∈ entries))
    | _ => none
  | _ => none

theorem replaceObject_at (heap : Heap) (address : Nat) (object : Object) :
    replaceObject heap address object address = some object := by
  simp [replaceObject]

theorem replaceObject_other (heap : Heap) (address location : Nat) (object : Object)
    (different : location ≠ address) :
    replaceObject heap address object location = heap location := by
  simp [replaceObject, different]

inductive ArrayMutation (heap : Heap) : Heap → Prop where
  | change {address : Nat} {before after : List Value}
      (read : heap address = some (.array before)) :
      ArrayMutation heap (replaceObject heap address (.array after))

theorem arrayAppend_mutation (heap after : Heap) (receiver value : Value)
    (run : arrayAppend heap receiver value = some after) : ArrayMutation heap after := by
  cases receiver <;> simp [arrayAppend] at run
  rename_i address
  cases read : heap address <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact .change read

theorem arrayRemove_mutation (heap after : Heap) (receiver value : Value)
    (run : arrayRemove heap receiver value = some after) : ArrayMutation heap after := by
  cases receiver <;> simp [arrayRemove] at run
  rename_i address
  cases read : heap address <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  rcases run with ⟨_, rfl⟩
  exact .change read

theorem arrayMutation_dictionary (heap after : Heap) (run : ArrayMutation heap after)
    (address : Nat) (entries : Int → Option Value) (order : List Int)
    (dictionary : heap address = some (.dictionary entries order)) :
    after address = heap address := by
  cases run with
  | @change mutated before next read =>
    apply replaceObject_other
    intro same
    subst mutated
    rw [dictionary] at read
    cases read

theorem arrayMutation_attributes (heap after : Heap) (run : ArrayMutation heap after)
    (address : Nat) (entries : String → Option Value) (order : List String)
    (attributes : heap address = some (.attributes entries order)) :
    after address = heap address := by
  cases run with
  | @change mutated before next read =>
    apply replaceObject_other
    intro same
    subst mutated
    rw [attributes] at read
    cases read

theorem arrayMutation_attribute_read (heap after : Heap) (run : ArrayMutation heap after)
    (receiver : Value) (name : String) :
    readAttribute after receiver name = readAttribute heap receiver name := by
  cases receiver <;> simp only [readAttribute]
  rename_i address
  cases run with
  | @change mutated before next read =>
    by_cases same : address = mutated
    · subst address
      simp [replaceObject, read]
    · simp [replaceObject, same]

theorem dictionaryWrite_dictionary (heap after : Heap) (address : Nat)
    (entries : Int → Option Value) (order : List Int) (key : Int) (value : Value)
    (read : heap address = some (.dictionary entries order))
    (run : dictionaryWrite heap (.reference address) key value = some after) :
    after address = some (.dictionary
      (fun index => if index = key then some value else entries index)
      (if entries key = none then order ++ [key] else order)) := by
  simp only [dictionaryWrite, read, Option.some.injEq] at run
  cases run
  exact replaceObject_at _ _ _

theorem dictionaryWrite_attribute_read (heap after : Heap) (receiver : Value) (key : Int)
    (value tree : Value) (name : String)
    (run : dictionaryWrite heap receiver key value = some after) :
    readAttribute after tree name = readAttribute heap tree name := by
  cases receiver <;> simp [dictionaryWrite] at run
  rename_i address
  cases read : heap address <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  cases tree <;> simp only [readAttribute]
  rename_i location
  by_cases same : location = address
  · subst location
    simp [replaceObject, read]
  · simp [replaceObject, same]

end LNF.Reducible.DfsD3

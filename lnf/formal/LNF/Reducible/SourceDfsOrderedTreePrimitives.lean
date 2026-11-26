module

public import LNF.Reducible.SourceDfsActiveStorageOuter

public section

/-! Ordinary nonnegative list.insert and first native list.index. The ordered
    Tree source uses zero or a successful index+1; current operands, first
    matching occurrence and normal failure are retained. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def arrayInsertAt (heap : Heap) (receiver : Value) (index : Nat) (value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) =>
      some (replaceObject heap address (.array (values.take index ++ [value] ++ values.drop index)))
    | _ => none
  | _ => none

@[expose] def arrayFirstIndex (heap : Heap) (receiver value : Value) : Option Nat :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) => values.findIdx? (fun entry => decide (entry = value))
    | _ => none
  | _ => none

theorem arrayInsertAt_mutation {heap after : Heap} {receiver value : Value} {index : Nat}
    (run : arrayInsertAt heap receiver index value = some after) : ArrayMutation heap after := by
  cases receiver <;> simp [arrayInsertAt] at run
  rename_i address
  cases typed : heap address <;> simp [typed] at run
  rename_i object
  cases object <;> simp at run
  cases run
  exact .change typed

theorem arrayFirstIndex_readonly {heap : Heap} {address : Nat} {values : List Value} {value : Value}
    (typed : heap address = some (.array values)) :
    arrayFirstIndex heap (.reference address) value = values.findIdx? (fun entry => decide (entry = value)) := by
  simp [arrayFirstIndex, typed]

inductive OrderedTreeInsertion where
  | first
  | after (previous : Int)

@[expose] def orderedTreeInsert (heap : Heap) (receiver : Value) (method : OrderedTreeInsertion) (target : Int) : Option Heap := do
  match method with
  | .first => arrayInsertAt heap receiver 0 (.integer target)
  | .after previous =>
    let index ← arrayFirstIndex heap receiver (.integer previous)
    arrayInsertAt heap receiver (index + 1) (.integer target)

theorem orderedTreeInsert_mutation {heap after : Heap} {receiver : Value} {method : OrderedTreeInsertion} {target : Int}
    (run : orderedTreeInsert heap receiver method target = some after) : ArrayMutation heap after := by
  cases method with
  | first => exact arrayInsertAt_mutation run
  | after previous =>
    cases index : arrayFirstIndex heap receiver (.integer previous) <;> simp [orderedTreeInsert, index] at run
    exact arrayInsertAt_mutation run

theorem orderedTreeInsert_after_absent_noNormal {heap after : Heap} {receiver : Value} {previous target : Int}
    (absent : arrayFirstIndex heap receiver (.integer previous) = none) :
    orderedTreeInsert heap receiver (.after previous) target ≠ some after := by
  simp [orderedTreeInsert, absent]

end LNF.Reducible.DfsD3

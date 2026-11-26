module

public import LNF.Reducible.SourceDfsGraphInputTags

public section

/-! Ordinary Tree instance attribute assignment, backed by its attributes map.
    This is attribute assignment on the concrete class, not private dictionary
    indexing. Current class attributes use the same map payload representation;
    no Python descriptor/callback/ABI/physical read-count claim is made. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def treeAttributeAssign (heap : Heap) (tree : Value) (name : String) (value : Value) : Option Heap :=
  match tree with
  | .reference address =>
    match heap address with
    | some (.attributes entries order) => some (replaceObject heap address (.attributes
      (fun current => if current = name then some value else entries current)
      (if entries name = none then order ++ [name] else order)))
    | _ => none
  | _ => none

@[expose] def ownedTreeAttributeAssign (before : OwnedHeap) (tree : Nat) (name : String) (value : Value) : Option OwnedHeap := do
  let heap ← treeAttributeAssign before.heap (.reference tree) name value
  pure ⟨heap, before.owners⟩

theorem treeAttributeAssign_result {heap after : Heap} {tree : Nat} {entries : String → Option Value} {order : List String}
    {name : String} {value : Value} (typed : heap tree = some (.attributes entries order))
    (run : treeAttributeAssign heap (.reference tree) name value = some after) :
    after = replaceObject heap tree (.attributes (fun current => if current = name then some value else entries current)
      (if entries name = none then order ++ [name] else order)) := by
  simpa [treeAttributeAssign, typed] using run.symm

theorem treeAttributeAssign_read {heap after : Heap} {tree : Nat} {entries : String → Option Value} {order : List String}
    {name current : String} {value : Value} (typed : heap tree = some (.attributes entries order))
    (run : treeAttributeAssign heap (.reference tree) name value = some after) :
    readAttribute after (.reference tree) current = if current = name then some value else entries current := by
  rw [treeAttributeAssign_result typed run]
  simp [readAttribute, replaceObject]

theorem treeAttributeAssign_other {heap after : Heap} {tree location : Nat} {entries : String → Option Value}
    {order : List String} {name : String} {value : Value} (typed : heap tree = some (.attributes entries order))
    (run : treeAttributeAssign heap (.reference tree) name value = some after) (different : location ≠ tree) :
    after location = heap location := by
  rw [treeAttributeAssign_result typed run]
  simp [replaceObject, different]

theorem ownedTreeAttributeAssign_owners {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (run : ownedTreeAttributeAssign before tree name value = some after) : after.owners = before.owners := by
  cases actual : treeAttributeAssign before.heap (.reference tree) name value with
  | none => simp [ownedTreeAttributeAssign, actual] at run
  | some heap =>
    have equal : (⟨heap, before.owners⟩ : OwnedHeap) = after := by simpa [ownedTreeAttributeAssign, actual] using run
    rw [← equal]

theorem ownedTreeAttributeAssign_heapRun {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    treeAttributeAssign before.heap (.reference tree) name value = some after.heap := by
  cases actual : treeAttributeAssign before.heap (.reference tree) name value with
  | none => simp [ownedTreeAttributeAssign, actual] at run
  | some heap =>
    have equal : (⟨heap, before.owners⟩ : OwnedHeap) = after := by simpa [ownedTreeAttributeAssign, actual] using run
    simpa [← equal] using actual

theorem ownedTreeAttributeAssign_live {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (live : StorageLive before) (run : ownedTreeAttributeAssign before tree name value = some after) : StorageLive after := by
  have actual := ownedTreeAttributeAssign_heapRun run
  have owners := ownedTreeAttributeAssign_owners run
  cases typed : before.heap tree with
  | none => simp [treeAttributeAssign, typed] at actual
  | some object =>
    cases object <;> simp [treeAttributeAssign, typed] at actual
    rename_i entries order
    have afterHeap := actual.symm
    intro location role owned
    rw [owners] at owned
    by_cases same : location = tree
    · exact ⟨.attributes (fun current => if current = name then some value else entries current)
        (if entries name = none then order ++ [name] else order), by simp [afterHeap, replaceObject, same]⟩
    · obtain ⟨oldObject, oldRead⟩ := live location role owned
      exact ⟨oldObject, by simpa [afterHeap, replaceObject, same] using oldRead⟩

theorem ownedTreeAttributeAssign_roleFrame {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (live : StorageLive before) (treeOwned : before.owners tree = some .treeAttributes)
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    RoleHeapFrame before.owners before.heap after.heap .treeAttributes := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap tree with
  | none => simp [treeAttributeAssign, typed] at actual
  | some object =>
    cases object <;> simp [treeAttributeAssign, typed] at actual
    rename_i entries order
    rw [← actual]
    exact replaceOwned_roleFrame _ treeOwned

end LNF.Reducible.DfsD3

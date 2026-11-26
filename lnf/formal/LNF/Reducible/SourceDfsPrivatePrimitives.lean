module

public import LNF.Reducible.SourceDfsGraphProtection

public section

/-! Ordinary source private string-key dictionaries, membership-only visited
    sets, and list pop. String maps reuse Object.attributes' map payload; the
    operations below are dictionary indexing, not Python attribute access.
    Logical private roles annotate fresh objects and derive separation; no
    allocator, ABI, set iteration order or physical runtime claim. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def privateFrameRole : StorageRole := .privateStorage 0
@[expose] def privateBufferRole : StorageRole := .privateStorage 1
@[expose] def privateStackRole : StorageRole := .privateStorage 2
@[expose] def privateVisitedRole : StorageRole := .privateStorage 3

@[expose] def stringKeyRead (heap : Heap) (receiver : Value) (key : String) : Option Value :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.attributes entries _) => entries key
    | _ => none
  | _ => none

@[expose] def stringKeyWrite (heap : Heap) (receiver : Value) (key : String) (value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.attributes entries order) =>
      some (replaceObject heap address (.attributes
        (fun current => if current = key then some value else entries current)
        (if entries key = none then order ++ [key] else order)))
    | _ => none
  | _ => none

@[expose] def visitedInsert (heap : Heap) (receiver value : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.set values) =>
      if value ∈ values then some heap else some (replaceObject heap address (.set (value :: values)))
    | _ => none
  | _ => none

@[expose] def arrayPopLast (heap : Heap) (receiver : Value) : Option (Value × Heap) :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) =>
      match values.reverse with
      | [] => none
      | last :: rest => some (last, replaceObject heap address (.array rest.reverse))
    | _ => none
  | _ => none

@[expose] def RoleHeapFrame (owners : StorageOwners) (heap after : Heap) (mutated : StorageRole) : Prop :=
  ∀ address role, owners address = some role → role ≠ mutated → after address = heap address

theorem replaceOwned_roleFrame {owners : StorageOwners} {heap : Heap} {address : Nat} {role : StorageRole}
    (object : Object) (owned : owners address = some role) :
    RoleHeapFrame owners heap (replaceObject heap address object) role := by
  intro other otherRole old different
  exact replaceObject_other _ _ _ _ (storage_roles_separate owners other address otherRole role old owned different)

theorem replaceObject_storageLive {state : OwnedHeap} (address : Nat) (object : Object)
    (live : StorageLive state) : StorageLive ⟨replaceObject state.heap address object, state.owners⟩ := by
  intro location role owned
  by_cases same : location = address
  · exact ⟨object, by simp [replaceObject, same]⟩
  · obtain ⟨old, read⟩ := live location role owned
    exact ⟨old, by simp [replaceObject, same, read]⟩

theorem stringKeyWrite_result {heap after : Heap} {address : Nat} {entries : String → Option Value}
    {order : List String} {key : String} {value : Value}
    (read : heap address = some (.attributes entries order))
    (run : stringKeyWrite heap (.reference address) key value = some after) :
    after = replaceObject heap address (.attributes
      (fun current => if current = key then some value else entries current)
      (if entries key = none then order ++ [key] else order)) := by
  simpa [stringKeyWrite, read] using run.symm

theorem stringKeyWrite_at {heap after : Heap} {address : Nat} {entries : String → Option Value}
    {order : List String} {key : String} {value : Value}
    (read : heap address = some (.attributes entries order))
    (run : stringKeyWrite heap (.reference address) key value = some after) (current : String) :
    stringKeyRead after (.reference address) current =
      if current = key then some value else entries current := by
  rw [stringKeyWrite_result read run]
  simp [stringKeyRead, replaceObject]

theorem stringKeyWrite_other {heap after : Heap} {address location : Nat} {entries : String → Option Value}
    {order : List String} {key : String} {value : Value}
    (read : heap address = some (.attributes entries order))
    (run : stringKeyWrite heap (.reference address) key value = some after) (different : location ≠ address) :
    after location = heap location := by
  rw [stringKeyWrite_result read run]
  exact replaceObject_other _ _ _ _ different

theorem stringKeyWrite_roleFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {entries : String → Option Value} {order : List String} {key : String} {value : Value} {role : StorageRole}
    (read : heap address = some (.attributes entries order)) (owned : owners address = some role)
    (run : stringKeyWrite heap (.reference address) key value = some after) : RoleHeapFrame owners heap after role := by
  rw [stringKeyWrite_result read run]
  exact replaceOwned_roleFrame _ owned

theorem visitedInsert_result {heap after : Heap} {address : Nat} {values : List Value} {value : Value}
    (read : heap address = some (.set values))
    (run : visitedInsert heap (.reference address) value = some after) :
    after = if value ∈ values then heap else replaceObject heap address (.set (value :: values)) := by
  by_cases present : value ∈ values <;> simpa [visitedInsert, read, present] using run.symm

theorem visitedInsert_roleFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {values : List Value} {value : Value} {role : StorageRole}
    (read : heap address = some (.set values)) (owned : owners address = some role)
    (run : visitedInsert heap (.reference address) value = some after) : RoleHeapFrame owners heap after role := by
  rw [visitedInsert_result read run]
  split
  · intro location oldRole old different; rfl
  · exact replaceOwned_roleFrame _ owned

theorem arrayPopLast_onReverse {heap after : Heap} {address : Nat} {first : Value} {rest : List Value}
    (read : heap address = some (.array (first :: rest).reverse))
    (run : arrayPopLast heap (.reference address) = some (first, after)) :
    after = replaceObject heap address (.array rest.reverse) := by
  simpa [arrayPopLast, read] using run.symm

theorem arrayPopLast_roleFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {first : Value} {rest : List Value} {role : StorageRole}
    (read : heap address = some (.array (first :: rest).reverse)) (owned : owners address = some role)
    (run : arrayPopLast heap (.reference address) = some (first, after)) : RoleHeapFrame owners heap after role := by
  rw [arrayPopLast_onReverse read run]
  exact replaceOwned_roleFrame _ owned

end LNF.Reducible.DfsD3

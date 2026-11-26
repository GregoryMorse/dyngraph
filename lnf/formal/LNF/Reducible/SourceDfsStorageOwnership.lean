module

public import LNF.Reducible.SourceDfsHeapMutation

@[expose] public section

/-! Fresh ordinary source objects carry a logical role. Role separation is
    derived from allocation on the SAME heap, not postulated for arbitrary
    compatible arrays/dictionaries. No malloc/ABI/GC behavior is claimed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive StorageRole where
  | treeAttributes
  | childDictionary
  | parentDictionary
  | levelDictionary
  | childList (node : Int)
  | rootChildren
  | intervalDictionary
  | intervalList (node : Int)
  | reverseDictionary
  | privateStorage (allocation : Nat)
  deriving DecidableEq

def StorageRole.isTree : StorageRole → Bool
  | .treeAttributes | .childDictionary | .parentDictionary | .levelDictionary
    | .childList _ | .rootChildren => true
  | _ => false

abbrev StorageOwners := Nat → Option StorageRole

structure OwnedHeap where
  heap : Heap
  owners : StorageOwners

def StorageLive (state : OwnedHeap) : Prop :=
  ∀ address role, state.owners address = some role → ∃ object, state.heap address = some object

def unownedHeap (heap : Heap) : OwnedHeap := ⟨heap, fun _ => none⟩

def allocateOwned (state : OwnedHeap) (address : Nat) (role : StorageRole)
    (object : Object) : Option OwnedHeap :=
  match state.heap address with
  | none => some ⟨replaceObject state.heap address object,
      fun location => if location = address then some role else state.owners location⟩
  | some _ => none

theorem storageLive_unowned (heap : Heap) : StorageLive (unownedHeap heap) := by
  intro address role owned
  cases owned

theorem allocateOwned_fresh {state next : OwnedHeap} {address : Nat} {role : StorageRole}
    {object : Object} (run : allocateOwned state address role object = some next) :
    state.heap address = none := by
  cases read : state.heap address <;> simp [allocateOwned, read] at run
  rfl

theorem allocateOwned_result {state next : OwnedHeap} {address : Nat} {role : StorageRole}
    {object : Object} (run : allocateOwned state address role object = some next) :
    next.heap = replaceObject state.heap address object ∧
    next.owners = fun location => if location = address then some role else state.owners location := by
  have fresh := allocateOwned_fresh run
  simp only [allocateOwned, fresh, Option.some.injEq] at run
  cases run
  exact ⟨rfl, rfl⟩

theorem allocateOwned_live {state next : OwnedHeap} {address : Nat} {role : StorageRole}
    {object : Object} (live : StorageLive state)
    (run : allocateOwned state address role object = some next) : StorageLive next := by
  obtain ⟨heap, owners⟩ := allocateOwned_result run
  intro location owner owned
  rw [owners] at owned
  by_cases same : location = address
  · exact ⟨object, by simp [heap, replaceObject, same]⟩
  · have old : state.owners location = some owner := by simpa [same] using owned
    obtain ⟨oldObject, oldRead⟩ := live location owner old
    exact ⟨oldObject, by simpa [heap, replaceObject, same] using oldRead⟩

theorem allocateOwned_old_frame {state next : OwnedHeap} {address location : Nat}
    {role oldRole : StorageRole} {object : Object} (live : StorageLive state)
    (owned : state.owners location = some oldRole)
    (run : allocateOwned state address role object = some next) :
    next.heap location = state.heap location ∧ next.owners location = state.owners location := by
  have fresh := allocateOwned_fresh run
  obtain ⟨oldObject, read⟩ := live location oldRole owned
  have separate : location ≠ address := by
    intro same
    rw [same, fresh] at read
    cases read
  obtain ⟨heap, owners⟩ := allocateOwned_result run
  simp [heap, owners, replaceObject, separate]

theorem allocateOwned_new_role {state next : OwnedHeap} {address : Nat} {role : StorageRole}
    {object : Object} (run : allocateOwned state address role object = some next) :
    next.owners address = some role ∧ next.heap address = some object := by
  obtain ⟨heap, owners⟩ := allocateOwned_result run
  simp [heap, owners, replaceObject]

theorem storage_roles_separate (owners : StorageOwners) (first second : Nat)
    (role other : StorageRole) (owned : owners first = some role)
    (ownedOther : owners second = some other) (different : role ≠ other) : first ≠ second := by
  intro same
  subst second
  exact different (Option.some.inj (owned.symm.trans ownedOther))

theorem arrayMutation_storageLive {state : OwnedHeap} {after : Heap}
    (live : StorageLive state) (run : ArrayMutation state.heap after) :
    StorageLive ⟨after, state.owners⟩ := by
  cases run with
  | @change address before values read =>
    intro location role owned
    by_cases same : location = address
    · exact ⟨.array values, by simp [replaceObject, same]⟩
    · obtain ⟨object, old⟩ := live location role owned
      exact ⟨object, by simpa [replaceObject, same] using old⟩

theorem dictionaryWrite_storageLive {state : OwnedHeap} {after : Heap}
    {receiver : Value} {key : Int} {value : Value} (live : StorageLive state)
    (run : dictionaryWrite state.heap receiver key value = some after) :
    StorageLive ⟨after, state.owners⟩ := by
  cases receiver <;> simp [dictionaryWrite] at run
  rename_i address
  cases read : state.heap address <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  rename_i entries order
  cases run
  intro location role owned
  by_cases same : location = address
  · exact ⟨.dictionary (fun index => if index = key then some value else entries index)
      (if entries key = none then order ++ [key] else order), by simp [replaceObject, same]⟩
  · obtain ⟨object, old⟩ := live location role owned
    exact ⟨object, by simpa [replaceObject, same] using old⟩

inductive OwnedStorageStep : OwnedHeap → OwnedHeap → Prop where
  | allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (run : allocateOwned before address role object = some after) : OwnedStorageStep before after
  | array {before : OwnedHeap} {after : Heap} (run : ArrayMutation before.heap after) :
      OwnedStorageStep before ⟨after, before.owners⟩
  | dictionary {before : OwnedHeap} {after : Heap} {receiver : Value} {key : Int} {value : Value}
      (run : dictionaryWrite before.heap receiver key value = some after) :
      OwnedStorageStep before ⟨after, before.owners⟩

inductive OwnedStorageRun : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : OwnedStorageRun state state
  | step {before middle after : OwnedHeap} (head : OwnedStorageStep before middle)
      (tail : OwnedStorageRun middle after) : OwnedStorageRun before after

theorem ownedStorageStep_live {before after : OwnedHeap} (live : StorageLive before)
    (run : OwnedStorageStep before after) : StorageLive after := by
  cases run with
  | allocate run => exact allocateOwned_live live run
  | array run => exact arrayMutation_storageLive live run
  | dictionary run => exact dictionaryWrite_storageLive live run

theorem ownedStorageRun_live {before after : OwnedHeap} (live : StorageLive before)
    (run : OwnedStorageRun before after) : StorageLive after := by
  induction run with
  | done => exact live
  | step head tail ih => exact ih (ownedStorageStep_live live head)

theorem ownedStorageRun_from_source {heap : Heap} {after : OwnedHeap}
    (run : OwnedStorageRun (unownedHeap heap) after) : StorageLive after :=
  ownedStorageRun_live (storageLive_unowned heap) run

/- A new list then a dictionary pointer store: Tree.succ[n]=[] and
   dfs_int[n]=[...]. The role is attached by allocation, not by a post-state. -/
inductive OwnedArrayStoreRun (before : OwnedHeap) (dictionary : Value) (key : Int)
    (address : Nat) (role : StorageRole) (values : List Value) : OwnedHeap → Prop where
  | store {allocated : OwnedHeap} {after : Heap}
      (allocate : allocateOwned before address role (.array values) = some allocated)
      (assign : dictionaryWrite allocated.heap dictionary key (.reference address) = some after) :
      OwnedArrayStoreRun before dictionary key address role values ⟨after, allocated.owners⟩

theorem ownedArrayStore_role {before after : OwnedHeap} {dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole} {values : List Value}
    (run : OwnedArrayStoreRun before dictionary key address role values after) :
    after.owners address = some role := by
  cases run with
  | store allocate assign => exact (allocateOwned_new_role allocate).1

theorem dictionaryWrite_read {heap after : Heap} {receiver : Value} {key : Int} {value : Value}
    (run : dictionaryWrite heap receiver key value = some after) :
    readSubscript after receiver (.integer key) = some value := by
  cases receiver <;> simp [dictionaryWrite] at run
  rename_i address
  cases read : heap address <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  simp [readSubscript, replaceObject]

theorem ownedArrayStore_pointer {before after : OwnedHeap} {dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole} {values : List Value}
    (run : OwnedArrayStoreRun before dictionary key address role values after) :
    readSubscript after.heap dictionary (.integer key) = some (.reference address) := by
  cases run with
  | store allocate assign => exact dictionaryWrite_read assign

theorem ownedArrayStore_live {before after : OwnedHeap} {dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole} {values : List Value} (live : StorageLive before)
    (run : OwnedArrayStoreRun before dictionary key address role values after) : StorageLive after := by
  cases run with
  | store allocate assign => exact dictionaryWrite_storageLive (allocateOwned_live live allocate) assign


theorem dictionaryWrite_array_frame {heap after : Heap} {receiver : Value} {key : Int} {value : Value}
    {address : Nat} {values : List Value} (array : heap address = some (.array values))
    (run : dictionaryWrite heap receiver key value = some after) : after address = heap address := by
  cases receiver <;> simp [dictionaryWrite] at run
  rename_i dictionary
  cases read : heap dictionary <;> simp [read] at run
  rename_i object
  cases object <;> simp at run
  cases run
  apply replaceObject_other
  intro same
  rw [same, read] at array
  cases array

theorem ownedArrayStore_values {before after : OwnedHeap} {dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole} {values : List Value}
    (run : OwnedArrayStoreRun before dictionary key address role values after) :
    after.heap address = some (.array values) := by
  cases run with
  | store allocate assign =>
    have array := (allocateOwned_new_role allocate).2
    exact (dictionaryWrite_array_frame array assign).trans array

end LNF.Reducible.DfsD3

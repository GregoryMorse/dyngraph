module

public import LNF.Reducible.SourceDfsJointStores

public section

/-! Actual in-place dictionary clear and fresh list-copy/pointer-store steps.
    Contents of a copy come from its SAME before heap source read. These prove
    storage provenance only; whole snapshot restoration is not asserted. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def dictionaryClear (heap : Heap) (receiver : Value) : Option Heap :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.dictionary _ _) => some (replaceObject heap address (.dictionary (fun _ => none) []))
    | _ => none
  | _ => none

theorem dictionaryClear_result {heap after : Heap} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : heap address = some (.dictionary entries order))
    (run : dictionaryClear heap (.reference address) = some after) :
    after = replaceObject heap address (.dictionary (fun _ => none) []) := by
  simpa [dictionaryClear, typed] using run.symm

theorem dictionaryClear_mutation {heap after : Heap} {receiver : Value}
    (run : dictionaryClear heap receiver = some after) : DictionaryMutation heap after := by
  cases receiver <;> simp [dictionaryClear] at run
  rename_i address
  cases typed : heap address <;> simp [typed] at run
  rename_i object
  cases object <;> simp at run
  rw [← run]
  exact .change typed

theorem dictionaryClear_roleFrame {before : OwnedHeap} {after : Heap} {address : Nat}
    {entries : Int → Option Value} {order : List Int} {role : StorageRole}
    (typed : before.heap address = some (.dictionary entries order))
    (owned : before.owners address = some role)
    (run : dictionaryClear before.heap (.reference address) = some after) :
    RoleHeapFrame before.owners before.heap after role := by
  rw [dictionaryClear_result typed run]
  exact replaceOwned_roleFrame _ owned

theorem childRegistry_afterClear {before : OwnedHeap} {after : Heap} {receiver : Value}
    (registry : ChildCellRegistry before receiver)
    (run : dictionaryClear before.heap receiver = some after) :
    ChildCellRegistry ⟨after, before.owners⟩ receiver := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := registry.dictionary
  rw [reference] at run
  have result := dictionaryClear_result typed run
  have cleared : after address = some (.dictionary (fun _ => none) []) := by simp [result, replaceObject]
  refine ⟨⟨address, (fun _ => none), [], reference, cleared, owned⟩, ?_⟩
  intro node value read
  simp [reference, readSubscript, cleared] at read

@[expose] def timestampStorage_afterClear {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value}
    (storage : TimestampStorage owners heap intervals reverse)
    (run : dictionaryClear heap intervals = some after) : TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := fun _ => none
  intervalOrder := []
  intervalHeap := by
    rw [storage.intervalReference] at run
    simp [dictionaryClear_result storage.intervalHeap run, replaceObject]
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro node cell read
    rw [storage.intervalReference] at run
    have cleared : after storage.intervalAddress = some (.dictionary (fun _ => none) []) := by
      simp [dictionaryClear_result storage.intervalHeap run, replaceObject]
    simp [storage.intervalReference, readSubscript, cleared] at read

theorem jointBackendStorage_childClear {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : dictionaryClear before.heap (.reference children) = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  obtain ⟨clock⟩ := storage.clock
  obtain ⟨address, entries, order, reference, typed, owned⟩ := storage.children.dictionary
  have same : children = address := Value.reference.inj reference
  have frame := dictionaryClear_roleFrame typed owned (by simpa [same] using run)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.fields (dictionaryClear_mutation run)
  have clockFrame : ClockStorageFrame before.owners before.heap after := by
    intro location role locationOwned foreign
    exact frame location role locationOwned (by intro equal; rw [equal] at foreign; cases foreign)
  exact ⟨live storage.live, fields, childRegistry_afterClear storage.children run,
    ⟨timestampStorage_afterTreeFrame clock clockFrame⟩,
    graphSource_afterRoleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem jointBackendStorage_intervalClear {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : dictionaryClear before.heap (.reference intervals) = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  obtain ⟨clock⟩ := storage.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have frame := dictionaryClear_roleFrame clock.intervalHeap clock.intervalOwned (by simpa [same] using run)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.fields (dictionaryClear_mutation run)
  exact ⟨live storage.live, fields, childRegistry_afterRole storage.children frame (by simp) (by intro key; simp),
    ⟨timestampStorage_afterClear clock run⟩,
    graphSource_afterRoleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

inductive OwnedArrayCopyStoreRun (before : OwnedHeap) (source dictionary : Value) (key : Int)
    (address : Nat) (role : StorageRole) : OwnedHeap → Prop where
  | copy {sourceAddress : Nat} {values : List Value} {allocated : OwnedHeap} {after : Heap}
      (reference : source = .reference sourceAddress)
      (read : before.heap sourceAddress = some (.array values))
      (allocate : allocateOwned before address role (.array values) = some allocated)
      (assign : dictionaryWrite allocated.heap dictionary key (.reference address) = some after) :
      OwnedArrayCopyStoreRun before source dictionary key address role ⟨after, allocated.owners⟩

theorem ownedArrayCopyStore_forget {before after : OwnedHeap} {source dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole}
    (run : OwnedArrayCopyStoreRun before source dictionary key address role after) :
    ∃ sourceAddress values, source = .reference sourceAddress ∧ before.heap sourceAddress = some (.array values) ∧
      OwnedArrayStoreRun before dictionary key address role values after := by
  cases run with
  | copy reference read allocate assign => exact ⟨_, _, reference, read, .store allocate assign⟩

theorem ownedArrayCopyStore_contents {before after : OwnedHeap} {source dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole}
    (run : OwnedArrayCopyStoreRun before source dictionary key address role after) :
    ∃ sourceAddress values, source = .reference sourceAddress ∧ before.heap sourceAddress = some (.array values) ∧
      after.heap address = some (.array values) ∧ readSubscript after.heap dictionary (.integer key) = some (.reference address) := by
  obtain ⟨sourceAddress, values, reference, read, store⟩ := ownedArrayCopyStore_forget run
  exact ⟨sourceAddress, values, reference, read, ownedArrayStore_values store, ownedArrayStore_pointer store⟩

theorem jointBackendStorage_childCopy {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {source : Value} {node : Int} {address : Nat}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : OwnedArrayCopyStoreRun before source (.reference children) node address (.childList node) after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  obtain ⟨_, _, _, _, store⟩ := ownedArrayCopyStore_forget run
  exact jointBackendStorage_childStore storage store

theorem jointBackendStorage_intervalCopy {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {source : Value} {node : Int} {address : Nat}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : OwnedArrayCopyStoreRun before source (.reference intervals) node address (.intervalList node) after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  obtain ⟨_, _, _, _, store⟩ := ownedArrayCopyStore_forget run
  exact jointBackendStorage_intervalStore storage store

end LNF.Reducible.DfsD3

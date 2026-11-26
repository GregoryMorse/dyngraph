module

public import LNF.Reducible.SourceDfsDomainMutations

public section

/-! Maintained storage has no fixed graph domain or successor payload. A
    current graph view is constructed from current reads only at a call. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure MaintainedBackendStorage (state : OwnedHeap) (tree children intervals reverse graph : Nat) : Prop where
  core : BackendStorageCore state tree children intervals reverse
  graph : GraphCellRegistry state graph

theorem maintainedStorage_allocate {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {role : StorageRole} {object : Object}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : allocateOwned before address role object = some after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  ⟨backendCore_allocate storage.core run, graphRegistry_allocate storage.core.live storage.graph run⟩

theorem maintainedStorage_array {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph) (run : ArrayMutation before.heap after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  ⟨backendCore_array storage.core run, graphRegistry_array storage.graph run⟩

theorem maintainedStorage_set {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph) (run : SetMutation before.heap after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  ⟨backendCore_set storage.core run, graphRegistry_set storage.graph run⟩

theorem maintainedStorage_childStore {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {key : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : OwnedArrayStoreRun before (.reference children) key address (.childList key) values after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  have core := backendCore_childStore storage.core run
  cases run with
  | store allocate assign =>
    have next := maintainedStorage_allocate storage allocate
    obtain ⟨dictionary, entries, order, reference, typed, owned⟩ := next.core.children.dictionary
    have frame := dictionaryWrite_roleFrame typed owned (by simpa [reference] using assign)
    exact ⟨core, graphRegistry_roleFrame next.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem maintainedStorage_intervalStore {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {key : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : OwnedArrayStoreRun before (.reference intervals) key address (.intervalList key) values after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  have core := backendCore_intervalStore storage.core run
  cases run with
  | store allocate assign =>
    have next := maintainedStorage_allocate storage allocate
    obtain ⟨clock⟩ := next.core.clock
    have frame := dictionaryWrite_roleFrame clock.intervalHeap clock.intervalOwned
      (by simpa [clock.intervalReference] using assign)
    exact ⟨core, graphRegistry_roleFrame next.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem maintainedStorage_childDelete {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {key : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryDelete before.heap (.reference children) key = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨address, entries, order, reference, typed, owned⟩ := storage.core.children.dictionary
  have frame := dictionaryDelete_roleFrame typed owned (by simpa [reference] using run)
  exact ⟨backendCore_childDelete storage.core run,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

theorem maintainedStorage_intervalDelete {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {key : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryDelete before.heap (.reference intervals) key = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨clock⟩ := storage.core.clock
  have frame := dictionaryDelete_roleFrame clock.intervalHeap clock.intervalOwned
    (by simpa [clock.intervalReference] using run)
  exact ⟨backendCore_intervalDelete storage.core run,
    graphRegistry_roleFrame storage.graph frame (by simp [graphDictionaryRole]) (by simp [graphSuccessorRole])⟩

inductive MaintainedAuxiliaryRole : StorageRole → Prop where
  | parent : MaintainedAuxiliaryRole .parentDictionary
  | level : MaintainedAuxiliaryRole .levelDictionary
  | reverse : MaintainedAuxiliaryRole .reverseDictionary
  | auxiliary {token : Nat} (notGraph : token ≠ 5) (notSuccessor : token ≠ 6) : MaintainedAuxiliaryRole (.privateStorage token)

theorem maintainedStorage_otherDictionary {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph address : Nat} {role : StorageRole}
    {entries next : Int → Option Value} {order nextOrder : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some role)
    (allowed : MaintainedAuxiliaryRole role)
    (result : after = replaceObject before.heap address (.dictionary next nextOrder)) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  have core := backendCore_otherDictionary storage.core typed owned
    (by cases allowed <;> simp) (by intro key; cases allowed <;> simp) (by cases allowed <;> simp) result
  rw [result] at core ⊢
  have frame := replaceOwned_roleFrame (heap := before.heap) (.dictionary next nextOrder) owned
  exact ⟨core, graphRegistry_roleFrame storage.graph frame
    (by cases allowed <;> simp_all [graphDictionaryRole, ne_comm])
    (by cases allowed <;> simp_all [graphSuccessorRole, ne_comm])⟩

theorem maintainedStorage_otherWrite {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph address : Nat}
    {role : StorageRole} {entries : Int → Option Value} {order : List Int} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some role)
    (allowed : MaintainedAuxiliaryRole role)
    (run : dictionaryWrite before.heap (.reference address) key value = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  maintainedStorage_otherDictionary storage typed owned allowed (by simpa [dictionaryWrite, typed] using run.symm)

theorem maintainedStorage_otherDelete {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph address : Nat}
    {role : StorageRole} {entries : Int → Option Value} {order : List Int} {key : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some role)
    (allowed : MaintainedAuxiliaryRole role)
    (run : dictionaryDelete before.heap (.reference address) key = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph :=
  maintainedStorage_otherDictionary storage typed owned allowed (dictionaryDelete_result typed run)

inductive SourceGraphCellStoreRun (graph : Nat) (key : Int) (cell : Nat) (values : List Value)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | store {allocated : OwnedHeap} {after : Heap}
      (allocate : allocateOwned before cell graphSuccessorRole (.set values) = some allocated)
      (assign : dictionaryWrite allocated.heap (.reference graph) key (.reference cell) = some after) :
      SourceGraphCellStoreRun graph key cell values before ⟨after, allocated.owners⟩

theorem maintainedStorage_graphStore {before after : OwnedHeap} {tree children intervals reverse graph cell : Nat}
    {key : Int} {values : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceGraphCellStoreRun graph key cell values before after) :
    MaintainedBackendStorage after tree children intervals reverse graph := by
  cases run with
  | store allocate assign =>
    have next := maintainedStorage_allocate storage allocate
    obtain ⟨entries, order, typed⟩ := next.graph.typed
    have core := backendCore_otherDictionary next.core typed next.graph.owned
      (by simp [graphDictionaryRole]) (by intro key; simp [graphDictionaryRole]) (by simp [graphDictionaryRole])
      (by simpa [dictionaryWrite, typed] using assign.symm)
    exact ⟨core, graphRegistry_store next.graph (allocateOwned_new_role allocate).1 (allocateOwned_new_role allocate).2 assign⟩

theorem maintainedStorage_graphDelete {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {key : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryDelete before.heap (.reference graph) key = some after) :
    MaintainedBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graph := by
  obtain ⟨entries, order, typed⟩ := storage.graph.typed
  exact ⟨backendCore_otherDictionary storage.core typed storage.graph.owned
      (by simp [graphDictionaryRole]) (by intro key; simp [graphDictionaryRole]) (by simp [graphDictionaryRole])
      (dictionaryDelete_result typed run), graphRegistry_delete storage.graph run⟩

universe u
variable {N : Type u}

theorem maintainedStorage_currentJoint {state : OwnedHeap} {tree children intervals reverse graph : Nat}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : MaintainedBackendStorage state tree children intervals reverse graph) (address : graph = layout.dictionary)
    (reads : GraphInputReads state.heap layout root successors) :
    JointBackendStorage state tree children intervals reverse layout root successors := by
  have registry : GraphCellRegistry state layout.dictionary := by simpa [address] using storage.graph
  exact ⟨storage.core.live, storage.core.fields, storage.core.children, storage.core.clock, graphRegistry_currentMemory registry reads⟩

end LNF.Reducible.DfsD3

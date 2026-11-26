module

public import LNF.Reducible.SourceDfsJointStorage

public section

/-! Interleaved SAME-heap child and interval allocation/store operations derive
    the joint registry. Ordinary array writes preserve all registry clauses;
    before graph data is readonly during these backend operations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem childRegistry_dictionaryOwned {state : OwnedHeap} {address : Nat}
    (registry : ChildCellRegistry state (.reference address)) : state.owners address = some .childDictionary := by
  obtain ⟨dictionary, entries, order, equal, typed, owned⟩ := registry.dictionary
  have same : address = dictionary := Value.reference.inj equal
  simpa [same] using owned

theorem privateStorageFrame_ofRole {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (frame : RoleHeapFrame before.owners before.heap after role)
    (different : ∀ token, .privateStorage token ≠ role) : PrivateStorageFrame before ⟨after, before.owners⟩ := by
  intro address token owned
  exact ⟨frame address _ owned (different token), rfl⟩

theorem childRegistry_afterRole {before : OwnedHeap} {after : Heap} {receiver : Value} {role : StorageRole}
    (registry : ChildCellRegistry before receiver) (frame : RoleHeapFrame before.owners before.heap after role)
    (dictionaryDifferent : .childDictionary ≠ role) (cellDifferent : ∀ node, .childList node ≠ role) :
    ChildCellRegistry ⟨after, before.owners⟩ receiver := by
  obtain ⟨dictionary, entries, order, equal, typed, owned⟩ := registry.dictionary
  have dictFrame := frame dictionary .childDictionary owned dictionaryDifferent
  refine ⟨⟨dictionary, entries, order, equal, dictFrame.trans typed, owned⟩, ?_⟩
  intro node value read
  have beforeRead : readSubscript before.heap receiver (.integer node) = some value := by
    simpa only [equal, readSubscript, dictFrame] using read
  obtain ⟨address, values, reference, cellOwned, array⟩ := registry.cells node value beforeRead
  exact ⟨address, values, reference, cellOwned, (frame address (.childList node) cellOwned (cellDifferent node)).trans array⟩

@[expose] def timestampStorage_afterArray {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value}
    (storage : TimestampStorage owners heap intervals reverse) (run : ArrayMutation heap after) :
    TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (arrayMutation_dictionary _ _ run _ _ _ storage.intervalHeap).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro node cell read
    have frame := arrayMutation_dictionary _ _ run _ _ _ storage.intervalHeap
    have beforeRead : readSubscript heap intervals (.integer node) = some cell := by
      simpa only [storage.intervalReference, readSubscript, frame] using read
    exact storage.cellsOwned node cell beforeRead

theorem graphSource_afterArray {before : OwnedHeap} {after : Heap} {layout : GraphSourceLayout N}
    {root : N} {successors : N → List N} (memory : GraphSourceMemory before layout root successors)
    (run : ArrayMutation before.heap after) : GraphSourceMemory ⟨after, before.owners⟩ layout root successors := by
  obtain ⟨entries, order, typed⟩ := memory.dictionaryTyped
  have dictFrame := arrayMutation_dictionary _ _ run _ _ _ typed
  refine ⟨memory.dictionaryOwned, ⟨entries, order, dictFrame.trans typed⟩, ?_, ?_, memory.setsOwned, memory.realChildren⟩
  · intro node nonRoot
    simpa only [readSubscript, dictFrame] using memory.cellRead node nonRoot
  · intro node nonRoot
    cases run with
    | @change address values next changed =>
      have different : layout.cell node ≠ address := by
        intro same
        have setRead := memory.sets node nonRoot
        rw [same, changed] at setRead
        cases setRead
      simpa [replaceObject, different] using memory.sets node nonRoot

theorem jointBackendStorage_array {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : ArrayMutation before.heap after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  obtain ⟨clock⟩ := storage.clock
  exact ⟨arrayMutation_storageLive storage.live run, treeFieldRegistry_array storage.fields run,
    childRegistry_afterArray storage.children run, ⟨timestampStorage_afterArray clock run⟩,
    graphSource_afterArray storage.graph run⟩

theorem jointBackendStorage_childStore {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {node : Int} {address : Nat} {values : List Value}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : OwnedArrayStoreRun before (.reference children) node address (.childList node) values after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | store allocate assign =>
    have allocated := jointBackendStorage_allocate storage allocate
    obtain ⟨clock⟩ := allocated.clock
    have owned := childRegistry_dictionaryOwned allocated.children
    have frame := dictionaryWrite_tree_clockFrame owned rfl assign
    obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary allocated.fields (dictionaryWrite_dictionaryMutation assign)
    exact ⟨live allocated.live, fields,
      childRegistry_afterCellStore allocated.children (allocateOwned_new_role allocate).1 (allocateOwned_new_role allocate).2 assign,
      ⟨timestampStorage_afterTreeFrame clock frame⟩,
      graphSource_afterFrame allocated.graph (privateStorageFrame_tree frame)⟩

theorem jointBackendStorage_intervalStore {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N} {node : Int} {address : Nat} {values : List Value}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : OwnedArrayStoreRun before (.reference intervals) node address (.intervalList node) values after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | @store allocatedState heap allocate assign =>
    have allocated := jointBackendStorage_allocate storage allocate
    obtain ⟨clock⟩ := allocated.clock
    have intervalAddress : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have owned : allocatedState.owners intervals = some .intervalDictionary := by simpa [← intervalAddress] using clock.intervalOwned
    have typed : allocatedState.heap intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by simpa [← intervalAddress] using clock.intervalHeap
    have frame := dictionaryWrite_roleFrame typed owned assign
    obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary allocated.fields (dictionaryWrite_dictionaryMutation assign)
    exact ⟨live allocated.live, fields, childRegistry_afterRole allocated.children frame (by simp) (by intro key; simp),
      ⟨timestampStorage_afterCellStore clock (allocateOwned_new_role allocate).1 assign⟩,
      graphSource_afterFrame allocated.graph (privateStorageFrame_ofRole frame (by intro token; simp))⟩

end LNF.Reducible.DfsD3

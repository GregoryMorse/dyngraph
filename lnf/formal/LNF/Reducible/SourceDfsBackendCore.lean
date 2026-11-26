module

public import LNF.Reducible.SourceDfsInitClock

public section

/-! Tree/clock storage provenance does not depend on a fixed graph vertex type
    or payload. This is the necessary D3 bridge for actual graph/domain growth;
    current graph contents are decoded separately before each backend call. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure BackendStorageCore (state : OwnedHeap) (tree children intervals reverse : Nat) : Prop where
  live : StorageLive state
  fields : TreeFieldRegistry state tree
  children : ChildCellRegistry state (.reference children)
  clock : Nonempty (TimestampStorage state.owners state.heap (.reference intervals) (.reference reverse))

theorem backendCore_allocate {before after : OwnedHeap} {tree children intervals reverse address : Nat} {role : StorageRole} {object : Object}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : allocateOwned before address role object = some after) : BackendStorageCore after tree children intervals reverse := by
  obtain ⟨clock⟩ := core.clock
  exact ⟨allocateOwned_live core.live run, treeFieldRegistry_allocate core.live core.fields run,
    childRegistry_afterAllocation core.live core.children run, ⟨timestampStorage_afterAllocation core.live clock run⟩⟩

theorem backendCore_array {before : OwnedHeap} {after : Heap} {tree children intervals reverse : Nat}
    (core : BackendStorageCore before tree children intervals reverse) (run : ArrayMutation before.heap after) :
    BackendStorageCore ⟨after, before.owners⟩ tree children intervals reverse := by
  obtain ⟨clock⟩ := core.clock
  exact ⟨arrayMutation_storageLive core.live run, treeFieldRegistry_array core.fields run,
    childRegistry_afterArray core.children run, ⟨timestampStorage_afterArray clock run⟩⟩

theorem backendCore_childStore {before after : OwnedHeap} {tree children intervals reverse address : Nat} {key : Int} {values : List Value}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : OwnedArrayStoreRun before (.reference children) key address (.childList key) values after) :
    BackendStorageCore after tree children intervals reverse := by
  cases run with
  | store allocate assign =>
    have next := backendCore_allocate core allocate
    obtain ⟨clock⟩ := next.clock
    have frame := dictionaryWrite_tree_clockFrame (childRegistry_dictionaryOwned next.children) rfl assign
    obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary next.fields (dictionaryWrite_dictionaryMutation assign)
    exact ⟨live next.live, fields,
      childRegistry_afterCellStore next.children (allocateOwned_new_role allocate).1 (allocateOwned_new_role allocate).2 assign,
      ⟨timestampStorage_afterTreeFrame clock frame⟩⟩

theorem backendCore_intervalStore {before after : OwnedHeap} {tree children intervals reverse address : Nat} {key : Int} {values : List Value}
    (core : BackendStorageCore before tree children intervals reverse)
    (run : OwnedArrayStoreRun before (.reference intervals) key address (.intervalList key) values after) :
    BackendStorageCore after tree children intervals reverse := by
  cases run with
  | @store allocated afterHeap allocate assign =>
    have next := backendCore_allocate core allocate
    obtain ⟨clock⟩ := next.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have typed : allocated.heap intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by simpa [same] using clock.intervalHeap
    have owned : allocated.owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
    have frame := dictionaryWrite_roleFrame typed owned assign
    obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary next.fields (dictionaryWrite_dictionaryMutation assign)
    exact ⟨live next.live, fields, childRegistry_afterRole next.children frame (by decide) (by intro node; simp),
      ⟨timestampStorage_afterCellStore clock (allocateOwned_new_role allocate).1 assign⟩⟩

theorem backendCore_otherDictionary {before : OwnedHeap} {after : Heap} {tree children intervals reverse address : Nat}
    {entries next : Int → Option Value} {order nextOrder : List Int} {role : StorageRole}
    (core : BackendStorageCore before tree children intervals reverse)
    (typed : before.heap address = some (.dictionary entries order)) (owned : before.owners address = some role)
    (childDifferent : .childDictionary ≠ role) (listDifferent : ∀ key, .childList key ≠ role)
    (intervalDifferent : .intervalDictionary ≠ role)
    (result : after = replaceObject before.heap address (.dictionary next nextOrder)) :
    BackendStorageCore ⟨after, before.owners⟩ tree children intervals reverse := by
  rw [result]
  have frame := replaceOwned_roleFrame (heap := before.heap) (.dictionary next nextOrder) owned
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary core.fields (.change typed)
  obtain ⟨clock⟩ := core.clock
  exact ⟨live core.live, fields, childRegistry_afterRole core.children frame childDifferent listDifferent,
    ⟨timestampStorage_afterRoleFrame clock frame intervalDifferent⟩⟩

theorem sourceInitDfs_core {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (live : StorageLive before) (run : SourceInitDfsRun layout cell intervals reverse before after) :
    BackendStorageCore after layout.tree layout.successors intervals reverse := by
  cases run with
  | initializeRun tree clock =>
    obtain ⟨fields, constructedLive, children, frame⟩ := sourceTreeConstructor_joint live tree
    have clockStorage := sourceInitClock_storage constructedLive clock
    cases clock with
    | create list interval rev =>
      have listedLive := allocateOwned_live constructedLive list
      have intervalLive := allocateOwned_live listedLive interval
      have listedFields := treeFieldRegistry_allocate constructedLive fields list
      have intervalFields := treeFieldRegistry_allocate listedLive listedFields interval
      have listedChildren := childRegistry_afterAllocation constructedLive children list
      have intervalChildren := childRegistry_afterAllocation listedLive listedChildren interval
      exact ⟨allocateOwned_live intervalLive rev, treeFieldRegistry_allocate intervalLive intervalFields rev,
        childRegistry_afterAllocation intervalLive intervalChildren rev, clockStorage⟩

theorem sourceEmptyBackendSeed_core {before after : OwnedHeap} {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    {intervals reverse : Nat} (live : StorageLive before)
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    BackendStorageCore after layout.tree layout.successors intervals reverse := by
  cases run with
  | seed tree clock =>
    obtain ⟨fields, constructedLive, children, frame⟩ := sourceTreeConstructor_joint live tree
    have clockStorage := emptyClockConstruction_storage constructedLive clock
    cases clock with
    | dictionaries interval rev =>
      have nextLive := allocateOwned_live constructedLive interval
      exact ⟨allocateOwned_live nextLive rev,
        treeFieldRegistry_allocate nextLive (treeFieldRegistry_allocate constructedLive fields interval) rev,
        childRegistry_afterAllocation nextLive (childRegistry_afterAllocation constructedLive children interval) rev,
        clockStorage⟩

theorem sourceInitDfs_noStorageCertificate {heap : Heap} {after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse : Nat}
    (run : SourceInitDfsRun layout cell intervals reverse (unownedHeap heap) after) :
    BackendStorageCore after layout.tree layout.successors intervals reverse :=
  sourceInitDfs_core (storageLive_unowned heap) run

end LNF.Reducible.DfsD3

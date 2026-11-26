module

public import LNF.Reducible.SourceCallerFreshTreeLnfGraphRecovery

public section

/-! Current clock row contents follow SAME owned slot operations. Tree node
    methods derive protection of all non-Tree roles from actual receivers and
    fresh allocations; no fixed row address or after frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nodeClock_slotData {before : OwnedHeap} {after : Heap} {intervals reverse cell index : Nat} {key : Int} {value : Value}
    {data : Int → Option (List Value)} {order : List Int} {values : List Value}
    (clock : TimestampStorage before.owners before.heap (.reference intervals) (.reference reverse))
    (view : SnapshotDictionaryLists before.heap intervals data order) (actual : data key = some values)
    (read : readSubscript before.heap (.reference intervals) (.integer key) = some (.reference cell))
    (slot : arraySet before.heap (.reference cell) index value = some after) :
    SnapshotDictionaryLists after intervals (snapshotListDataSet data key (values.set index value)) order := by
  obtain ⟨found,foundRead,typed⟩ := snapshotDictionaryLists_dataRead view actual
  have same : cell = found := Value.reference.inj (Option.some.inj (read.symm.trans foundRead))
  subst found
  rw [arraySet_result typed slot]
  apply snapshotDictionaryLists_replaceRow view (family := StorageRole.intervalList)
    (fun _ _ sameRole => StorageRole.intervalList.inj sameRole) _ read
  intro current currentValue currentRead
  exact clock.cellsOwned current currentValue currentRead

theorem nodeTree_clockFrame_role {before : OwnedHeap} {after : Heap} {role : StorageRole}
    (tree : role.isTree = true) (frame : RoleHeapFrame before.owners before.heap after role) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun other => other.isTree = false) := by
  apply storedRegionFrame_ofRole frame
  intro other foreign same
  subst other
  rw [tree] at foreign
  cases foreign

theorem nodeTree_clockFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) :
    StoredRegionFrame before after (fun other => other.isTree = false) := fun location oldRole owned _ =>
      allocateOwned_old_frame (location := location) (oldRole := oldRole) live owned run

theorem nodeTree_clockFrame_write {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int} {value : Value}
    (owned : before.owners dictionary = some role) (tree : role.isTree = true)
    (run : dictionaryWrite before.heap (.reference dictionary) key value = some after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun other => other.isTree = false) := by
  obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType run
  exact nodeTree_clockFrame_role tree (dictionaryWrite_roleFrame typed owned run)

theorem nodeTree_clockFrame_store {before after : OwnedHeap} {dictionary cell : Nat} {role cellRole : StorageRole} {key : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some role) (tree : role.isTree = true)
    (run : OwnedArrayStoreRun before (.reference dictionary) key cell cellRole values after) :
    StoredRegionFrame before after (fun other => other.isTree = false) := by
  cases run with
  | store allocate assign =>
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact storedRegionFrame_trans (nodeTree_clockFrame_allocate live allocate) (nodeTree_clockFrame_write current tree assign)

theorem nodeTree_clockFrame_delete {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int}
    (owned : before.owners dictionary = some role) (tree : role.isTree = true)
    (run : dictionaryDelete before.heap (.reference dictionary) key = some after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun other => other.isTree = false) := by
  obtain ⟨entries,order,typed⟩ := dictionaryDelete_beforeType run
  exact nodeTree_clockFrame_role tree (dictionaryDelete_roleFrame typed owned run)

theorem nodeTree_clockFrame_append {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (tree : role.isTree = true)
    (run : arrayAppend before.heap (.reference address) value = some after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun other => other.isTree = false) :=
  fun location oldRole old foreign => ⟨arrayAppend_tree_clockFrame owned tree run location oldRole old foreign,rfl⟩

theorem nodeTree_clockFrame_remove {before : OwnedHeap} {after : Heap} {address : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (tree : role.isTree = true)
    (run : arrayRemove before.heap (.reference address) value = some after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun other => other.isTree = false) :=
  fun location oldRole old foreign => ⟨arrayRemove_tree_clockFrame owned tree run location oldRole old foreign,rfl⟩

theorem nodeClock_intervalData_frame {before after : OwnedHeap} {intervals reverse : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (clock : TimestampStorage before.owners before.heap (.reference intervals) (.reference reverse))
    (view : SnapshotDictionaryLists before.heap intervals data order)
    (frame : StoredRegionFrame before after (fun role => role.isTree = false)) : SnapshotDictionaryLists after.heap intervals data order := by
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have owned : before.owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
  exact snapshotDictionaryLists_region (region := fun role => role.isTree = false) view owned rfl
    (timestampStorage_arrayRegistry clock view) (fun _ => rfl) frame

end LNF.Reducible.DfsD3

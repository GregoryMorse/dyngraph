module

public import LNF.Reducible.SourceFreshTreeNodeRecovery

public section

/-! Actual node clock tails protect every old Tree role. Allocation freshness,
    current clock receiver provenance and source range steps derive each frame.
    These frames do not assert interval/reverse CONTENT recovery. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem nodeClock_ownedTreeFrame_trans {before middle after : OwnedHeap}
    (first : OwnedTreeFrame before middle) (second : OwnedTreeFrame middle after) : OwnedTreeFrame before after :=
  storedRegionFrame_trans first second

theorem nodeClock_childrenData_frame {before after : OwnedHeap} {children : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (registry : ChildCellRegistry before (.reference children))
    (view : SnapshotDictionaryLists before.heap children data order)
    (frame : OwnedTreeFrame before after) : SnapshotDictionaryLists after.heap children data order :=
  snapshotDictionaryLists_region (region := fun role => role.isTree = true) view (childRegistry_dictionaryOwned registry) rfl
    (childRegistry_arrayRegistry registry) (fun _ => rfl) frame

theorem nodeClock_intervalStore_treeFrame {before after : OwnedHeap} {dictionary cell : Nat}
    {node : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some .intervalDictionary)
    (run : OwnedArrayStoreRun before (.reference dictionary) node cell (.intervalList node) values after) :
    OwnedTreeFrame before after := by
  cases run with
  | store allocate assign =>
    have first := ownedTreeFrame_allocation live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact nodeClock_ownedTreeFrame_trans first
      (ownedTreeFrame_ofHeapFrame (dictionaryWrite_foreign_frame current rfl assign))

theorem nodeClock_reverseWrite_treeFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {key : Int} {value : Value} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact ownedTreeFrame_ofHeapFrame (dictionaryWrite_foreign_frame owned rfl run)

theorem nodeClock_removeStep_treeFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeClockStep intervals reverse index before.heap after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | preorder nodeRead lookup guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have first := ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame owned rfl slot)
    exact nodeClock_ownedTreeFrame_trans first
      (nodeClock_reverseWrite_treeFrame (maintainedStorage_array storage (arraySet_mutation slot)) write)
  | postorder nodeRead lookup guardRead guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have first := ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame owned rfl slot)
    exact nodeClock_ownedTreeFrame_trans first
      (nodeClock_reverseWrite_treeFrame (maintainedStorage_array storage (arraySet_mutation slot)) write)

theorem nodeClock_removeRange_treeFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index limit : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeRangeLoop intervals reverse limit index before.heap after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  generalize actual : before.heap = heap at run
  induction run generalizing before with
  | done heap finished =>
    cases before with
    | mk beforeHeap owners => change beforeHeap = heap at actual; subst beforeHeap; exact fun _ _ _ _ => ⟨rfl,rfl⟩
  | @step index beforeHeap middle afterHeap continues head tail ih =>
    have headRun : SourceRemoveNodeClockStep intervals reverse index before.heap middle := by simpa [actual] using head
    have history := sourceRemoveNodeClockStep_history storage headRun
    exact nodeClock_ownedTreeFrame_trans (nodeClock_removeStep_treeFrame storage headRun)
      (ih (maintainedHistory_projection storage history) rfl)

theorem nodeClock_delete_treeFrame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int}
    (owned : before.owners dictionary = some role) (foreign : role.isTree = false)
    (run : dictionaryDelete before.heap (.reference dictionary) key = some after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  obtain ⟨entries,order,typed⟩ := dictionaryDelete_beforeType run
  exact ownedTreeFrame_ofRole foreign (dictionaryDelete_roleFrame typed owned run)

theorem nodeClock_virtualAdd_nonrootFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun role => role.isTree = true ∧ role ≠ .rootChildren) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address,reference,owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    have actual := append
    cases typed : before.heap address <;> simp [arrayAppend,typed] at append
    rename_i object
    cases object <;> try simp at append
    exact storedRegionFrame_ofRole (arrayAppend_roleFrame typed owned actual) (fun _ member => member.2)
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

theorem nodeClock_virtualRemove_nonrootFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree root node root after) :
    StoredRegionFrame before ⟨after,before.owners⟩ (fun role => role.isTree = true ∧ role ≠ .rootChildren) := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip => exact fun _ _ _ _ => ⟨rfl,rfl⟩
    | virtualErase header virtual rootRead present erase =>
      obtain ⟨address,reference,owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at erase
      cases typed : before.heap address <;> simp [arrayRemove,typed] at erase
      rename_i object
      cases object <;> try simp at erase
      obtain ⟨present,effect⟩ := erase
      rw [← effect]
      exact storedRegionFrame_ofRole (replaceOwned_roleFrame _ owned) (fun _ member => member.2)
    | real header different => exact False.elim (different rfl)

end LNF.Reducible.DfsD3

module

public import LNF.Reducible.SourceDfsCallerEdgeData

public section

/-! Actual DFS node cleanup, including the entire current-end clock-shift
    loop. Current receivers derive from source reads and maintained storage.
    This protects saved payloads; it does not prove original-clock recovery
    after registering/removing a new caller node or LNF/UF field rollback. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotDictionaryDelete_frame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int}
    (owned : before.owners dictionary = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : dictionaryDelete before.heap (.reference dictionary) key = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := dictionaryDelete_beforeType run
  exact snapshotPayloadFrame_role (dictionaryDelete_roleFrame typed owned run) excluded

theorem sourceTreeRemoveNode_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) : SnapshotPayloadFrame before after := by
  cases run with
  | @remove childHeap parentHeap afterHeap parents root rootChildren guard childField childDelete parentField parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    have childOwned := treeFieldRegistry_readOwner (role := .childDictionary) storage.core.fields (by decide) childField
    have first := snapshotDictionaryDelete_frame childOwned (by simp [SnapshotPayloadRegion]) childDelete
    have childStorage := maintainedStorage_childDelete storage childDelete
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have second := snapshotDictionaryDelete_frame parentOwned (by simp [SnapshotPayloadRegion]) parentDelete
    obtain ⟨entries, order, typed⟩ := dictionaryDelete_beforeType parentDelete
    have parentStorage := maintainedStorage_otherDelete childStorage typed parentOwned MaintainedAuxiliaryRole.parent parentDelete
    have rootInteger : ∃ key, root = .integer key := by
      cases root <;> simp_all [readSubscript]
    obtain ⟨key, rootEq⟩ := rootInteger
    rw [rootEq] at rootList
    obtain ⟨address, values, reference, owned, actual⟩ := parentStorage.core.children.cells _ _ rootList
    rw [reference] at erase
    have third := snapshotArrayRemove_frame owned (by simp [SnapshotPayloadRegion]) erase
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem sourceRemoveNodeClockStep_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeClockStep intervals reverse index before.heap after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | preorder nodeRead lookup guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have first := snapshotArraySet_frame owned (by simp [SnapshotPayloadRegion]) slot
    exact snapshotPayloadFrame_trans first (sourceReverseWrite_snapshotFrame (maintainedStorage_array storage (arraySet_mutation slot)) write)
  | postorder nodeRead lookup guardRead guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have first := snapshotArraySet_frame owned (by simp [SnapshotPayloadRegion]) slot
    exact snapshotPayloadFrame_trans first (sourceReverseWrite_snapshotFrame (maintainedStorage_array storage (arraySet_mutation slot)) write)

theorem sourceRemoveNodeRangeLoop_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index limit : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeRangeLoop intervals reverse limit index before.heap after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  generalize actual : before.heap = heap at run
  induction run generalizing before with
  | done heap finished =>
    cases before with
    | mk beforeHeap owners => change beforeHeap = heap at actual; subst beforeHeap; exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @step index beforeHeap middle afterHeap continues head tail ih =>
    have headRun : SourceRemoveNodeClockStep intervals reverse index before.heap middle := by simpa [actual] using head
    have first := sourceRemoveNodeClockStep_snapshotFrame storage headRun
    have history := sourceRemoveNodeClockStep_history storage headRun
    exact snapshotPayloadFrame_trans first (ih (maintainedHistory_projection storage history) rfl)

theorem sourceReverseDelete_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {key : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryDelete before.heap (.reference reverse) key = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact snapshotDictionaryDelete_frame owned (by simp [SnapshotPayloadRegion]) run

theorem sourceVirtualTreeRemoveEdge_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree root node root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | virtualErase header virtual rootRead present erase =>
      obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at erase
      exact snapshotArrayRemove_frame owned (by simp [SnapshotPayloadRegion]) erase
    | real header different => exact False.elim (different rfl)

theorem sourceRemoveNodeDfs_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) : SnapshotPayloadFrame before after := by
  cases run with
  | @remove edgeHeap nodeRemoved loopHeap firstDeleted secondDeleted afterHeap edgeRoot limitRoot firstRoot secondRoot startEnd limitEnd firstEnd secondEnd startCell limitCell firstCell secondCell edgeArgument edge treeNode startLookup startRead limitRootRead limitLookup limitRead loop firstRootRead firstLookup firstRead firstDelete secondRootRead secondLookup secondRead secondDelete intervalDelete =>
    have first := sourceVirtualTreeRemoveEdge_snapshotFrame storage edge
    have edgeStorage := sourceTreeRemoveEdge_maintained storage edge
    have second := sourceTreeRemoveNode_snapshotFrame edgeStorage treeNode
    have nodeStorage := sourceTreeRemoveNode_maintained edgeStorage treeNode
    have third := sourceRemoveNodeRangeLoop_snapshotFrame nodeStorage loop
    have loopStorage := maintainedHistory_projection nodeStorage (sourceRemoveNodeRangeLoop_history nodeStorage loop)
    have fourth := sourceReverseDelete_snapshotFrame loopStorage firstDelete
    have firstStorage := maintainedHistory_projection loopStorage (sourceReverseDelete_history loopStorage firstDelete)
    have fifth := sourceReverseDelete_snapshotFrame firstStorage secondDelete
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseDelete_history firstStorage secondDelete)
    obtain ⟨clock⟩ := secondStorage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have owned : nodeRemoved.owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
    have sixth := snapshotDictionaryDelete_frame (before := ⟨secondDeleted, nodeRemoved.owners⟩) owned (by simp [SnapshotPayloadRegion]) intervalDelete
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second (snapshotPayloadFrame_trans third
      (snapshotPayloadFrame_trans fourth (snapshotPayloadFrame_trans fifth sixth))))

theorem sourceRemoveNodeDfs_snapshotContents {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := sourceRemoveNodeDfs_snapshotFrame storage run
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

end LNF.Reducible.DfsD3

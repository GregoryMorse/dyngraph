module

public import LNF.Reducible.SourceDfsSnapshotInsertionRestore

public section

/-! Actual default node creation protects captured payloads. Native dictionary
    and interval/root receivers derive CURRENT roles from preceding source
    operations and constructed registries; no final clock/payload certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotDictionaryWrite_frame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int} {value : Value}
    (owned : before.owners dictionary = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : dictionaryWrite before.heap (.reference dictionary) key value = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType run
  exact snapshotPayloadFrame_role (dictionaryWrite_roleFrame typed owned run) excluded

theorem snapshotArraySet_frame {before : OwnedHeap} {after : Heap} {address index : Nat} {role : StorageRole} {value : Value}
    (owned : before.owners address = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : arraySet before.heap (.reference address) index value = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  have actual := run
  cases typed : before.heap address <;> simp [arraySet, typed] at run
  rename_i object
  cases object <;> try simp at run
  exact snapshotPayloadFrame_role (arraySet_roleFrame typed owned actual) excluded

theorem snapshotOwnedArrayStore_frame {before after : OwnedHeap} {dictionary address : Nat} {role cellRole : StorageRole} {key : Int} {values : List Value}
    (live : StorageLive before) (owned : before.owners dictionary = some role) (excluded : ¬ SnapshotPayloadRegion role)
    (run : OwnedArrayStoreRun before (.reference dictionary) key address cellRole values after) : SnapshotPayloadFrame before after := by
  cases run with
  | store allocate assign =>
    have first := snapshotPayloadFrame_allocate live allocate
    have current := (allocateOwned_old_frame live owned allocate).2.trans owned
    exact snapshotPayloadFrame_trans first (snapshotDictionaryWrite_frame current excluded assign)

theorem sourceTreeAddNode_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : SnapshotPayloadFrame before after := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have first := snapshotOwnedArrayStore_frame storage.core.live (childRegistry_dictionaryOwned storage.core.children)
      (by simp [SnapshotPayloadRegion]) childRun
    have childStorage := maintainedStorage_childStore storage childRun
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have second := snapshotDictionaryWrite_frame parentOwner (by simp [SnapshotPayloadRegion]) parentAssign
    obtain ⟨entries, order, typed⟩ := dictionaryWrite_beforeType parentAssign
    have parentStorage := maintainedStorage_otherWrite childStorage typed parentOwner MaintainedAuxiliaryRole.parent parentAssign
    obtain ⟨dictionary, values, keys, reference, dictionaryTyped, dictionaryOwner⟩ := parentStorage.core.children.dictionary
    have same : children = dictionary := Value.reference.inj reference
    subst dictionary
    cases appendRoot <;> simp [readSubscript] at rootList
    rename_i rootKey
    have actual : readSubscript parentHeap (.reference children) (.integer rootKey) = some rootChildren := by
      simpa [readSubscript, dictionaryTyped] using rootList
    obtain ⟨address, array, cellReference, owned, cellTyped⟩ := parentStorage.core.children.cells rootKey rootChildren actual
    rw [cellReference] at append
    have third := snapshotArrayAppend_frame owned (by simp [SnapshotPayloadRegion]) append
    exact snapshotPayloadFrame_trans first (snapshotPayloadFrame_trans second third)

theorem sourceVirtualTreeAddEdge_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact snapshotArrayAppend_frame owned (by simp [SnapshotPayloadRegion]) append
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)

theorem sourceReverseWrite_snapshotFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {key : Int} {value : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryWrite before.heap (.reference reverse) key value = some after) : SnapshotPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have owned : before.owners reverse = some .reverseDictionary := by
    have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
    simpa [same] using clock.reverseOwned
  exact snapshotDictionaryWrite_frame owned (by simp [SnapshotPayloadRegion]) run

theorem sourceAddNodeDfs_snapshotFrame {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) : SnapshotPayloadFrame before after := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have f1 := sourceTreeAddNode_snapshotFrame storage treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have f2 := sourceVirtualTreeAddEdge_snapshotFrame nodeStorage edge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage edge
    obtain ⟨oldClock⟩ := edgeStorage.core.clock
    have intervalOwner : nodeAdded.owners intervals = some .intervalDictionary := by
      have same : intervals = oldClock.intervalAddress := Value.reference.inj oldClock.intervalReference
      simpa [same] using oldClock.intervalOwned
    have f3 := snapshotOwnedArrayStore_frame edgeStorage.core.live intervalOwner (by simp [SnapshotPayloadRegion]) interval
    have intervalStorage := maintainedStorage_intervalStore edgeStorage interval
    have f4 := sourceReverseWrite_snapshotFrame intervalStorage first
    have firstStorage := maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first)
    have f5 := sourceReverseWrite_snapshotFrame firstStorage second
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseWrite_history firstStorage second)
    obtain ⟨clock⟩ := secondStorage.core.clock
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned augmentedRoot augmentedCell augmentedLookup
    rw [reference] at slot
    have f6 := snapshotArraySet_frame owned (by simp [SnapshotPayloadRegion]) slot
    have slotStorage := maintainedStorage_array secondStorage (arraySet_mutation slot)
    have f7 := sourceReverseWrite_snapshotFrame slotStorage last
    exact snapshotPayloadFrame_trans f1 (snapshotPayloadFrame_trans f2 (snapshotPayloadFrame_trans f3
      (snapshotPayloadFrame_trans f4 (snapshotPayloadFrame_trans f5 (snapshotPayloadFrame_trans f6 f7)))))

theorem sourceAddNodeDfs_snapshotContents {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat}
    {node : Int} {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (saved : SnapshotSavedMemory before snapshot) (contents : DfsSnapshotContents before.heap snapshot data)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    DfsSnapshotContents after.heap snapshot data ∧ SnapshotSavedMemory after snapshot := by
  have frame := sourceAddNodeDfs_snapshotFrame storage run
  exact ⟨snapshotContents_payloadFrame saved contents frame, snapshotSavedMemory_payloadFrame saved frame⟩

end LNF.Reducible.DfsD3

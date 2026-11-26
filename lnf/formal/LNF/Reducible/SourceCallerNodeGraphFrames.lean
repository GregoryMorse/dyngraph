module

public import LNF.Reducible.SourceFreshContainerInverse

public section

/-! SAME actual DFS node operations derive graph5/6 protection. Generic
    maintained history permits graph writes and cannot supply these frames.
    Current receiver roles come from actual constructed storage/projections. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem graphDictionaryDelete_frame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole} {key : Int}
    (owned : before.owners dictionary = some role) (excluded : ¬ GraphPayloadRegion role)
    (run : dictionaryDelete before.heap (.reference dictionary) key = some after) : GraphPayloadFrame before ⟨after,before.owners⟩ := by
  obtain ⟨entries,order,typed⟩ := dictionaryDelete_beforeType run
  exact graphPayloadFrame_role (dictionaryDelete_roleFrame typed owned run) excluded

theorem sourceTreeAddNode_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : GraphPayloadFrame before after := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have first := graphOwnedArrayStore_frame storage.core.live (childRegistry_dictionaryOwned storage.core.children)
      (by simp [GraphPayloadRegion]) childRun
    have childStorage := maintainedStorage_childStore storage childRun
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have second := graphDictionaryWrite_frame parentOwner (by simp [GraphPayloadRegion]) parentAssign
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
    have third := graphArrayAppend_frame owned (by simp [GraphPayloadRegion]) append
    exact graphPayloadFrame_trans first (graphPayloadFrame_trans second third)

theorem sourceVirtualTreeAddEdge_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact graphArrayAppend_frame owned (by simp [GraphPayloadRegion]) append
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)


theorem sourceAddNodeDfs_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph childCell intervalCell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) : GraphPayloadFrame before after := by
  cases run with
  | @add nodeAdded intervalled edgeHeap firstReverse secondReverse slotted afterHeap edgeRoot intervalRoot augmentedRoot rhsRoot lhsRoot time oldEnd finalStamp initialCell augmentedCell finalCell treeNode edgeArgument edge intervalRootRead initialLookup initialEnd interval first second augmentedRootRead augmentedLookup augmentedEnd slot rhsRootRead lhsRootRead finalLookup finalEnd last =>
    have f1 := sourceTreeAddNode_graphFrame storage treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have f2 := sourceVirtualTreeAddEdge_graphFrame nodeStorage edge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage edge
    obtain ⟨oldClock⟩ := edgeStorage.core.clock
    have intervalOwner : nodeAdded.owners intervals = some .intervalDictionary := by
      have same : intervals = oldClock.intervalAddress := Value.reference.inj oldClock.intervalReference
      simpa [same] using oldClock.intervalOwned
    have f3 := graphOwnedArrayStore_frame edgeStorage.core.live intervalOwner (by simp [GraphPayloadRegion]) interval
    have intervalStorage := maintainedStorage_intervalStore edgeStorage interval
    have f4 := sourceReverseWrite_graphFrame intervalStorage first
    have firstStorage := maintainedHistory_projection intervalStorage (sourceReverseWrite_history intervalStorage first)
    have f5 := sourceReverseWrite_graphFrame firstStorage second
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseWrite_history firstStorage second)
    obtain ⟨clock⟩ := secondStorage.core.clock
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned augmentedRoot augmentedCell augmentedLookup
    rw [reference] at slot
    have f6 := graphArraySet_frame owned (by simp [GraphPayloadRegion]) slot
    have slotStorage := maintainedStorage_array secondStorage (arraySet_mutation slot)
    have f7 := sourceReverseWrite_graphFrame slotStorage last
    exact graphPayloadFrame_trans f1 (graphPayloadFrame_trans f2 (graphPayloadFrame_trans f3
      (graphPayloadFrame_trans f4 (graphPayloadFrame_trans f5 (graphPayloadFrame_trans f6 f7)))))


theorem sourceTreeRemoveNode_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) : GraphPayloadFrame before after := by
  cases run with
  | @remove childHeap parentHeap afterHeap parents root rootChildren guard childField childDelete parentField parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    have childOwned := treeFieldRegistry_readOwner (role := .childDictionary) storage.core.fields (by decide) childField
    have first := graphDictionaryDelete_frame childOwned (by simp [GraphPayloadRegion]) childDelete
    have childStorage := maintainedStorage_childDelete storage childDelete
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have second := graphDictionaryDelete_frame parentOwned (by simp [GraphPayloadRegion]) parentDelete
    obtain ⟨entries, order, typed⟩ := dictionaryDelete_beforeType parentDelete
    have parentStorage := maintainedStorage_otherDelete childStorage typed parentOwned MaintainedAuxiliaryRole.parent parentDelete
    have rootInteger : ∃ key, root = .integer key := by
      cases root <;> simp_all [readSubscript]
    obtain ⟨key, rootEq⟩ := rootInteger
    rw [rootEq] at rootList
    obtain ⟨address, values, reference, owned, actual⟩ := parentStorage.core.children.cells _ _ rootList
    rw [reference] at erase
    have third := graphArrayRemove_frame owned (by simp [GraphPayloadRegion]) erase
    exact graphPayloadFrame_trans first (graphPayloadFrame_trans second third)

theorem sourceRemoveNodeClockStep_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeClockStep intervals reverse index before.heap after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  cases run with
  | preorder nodeRead lookup guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have first := graphArraySet_frame owned (by simp [GraphPayloadRegion]) slot
    exact graphPayloadFrame_trans first (sourceReverseWrite_graphFrame (maintainedStorage_array storage (arraySet_mutation slot)) write)
  | postorder nodeRead lookup guardRead guard augmentedNodeRead augmentedLookup stampRead slot rhs write =>
    obtain ⟨address, reference, owned⟩ := clock.cellsOwned _ _ augmentedLookup
    rw [reference] at slot
    have first := graphArraySet_frame owned (by simp [GraphPayloadRegion]) slot
    exact graphPayloadFrame_trans first (sourceReverseWrite_graphFrame (maintainedStorage_array storage (arraySet_mutation slot)) write)

theorem sourceRemoveNodeRangeLoop_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {index limit : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeRangeLoop intervals reverse limit index before.heap after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  generalize actual : before.heap = heap at run
  induction run generalizing before with
  | done heap finished =>
    cases before with
    | mk beforeHeap owners => change beforeHeap = heap at actual; subst beforeHeap; exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | @step index beforeHeap middle afterHeap continues head tail ih =>
    have headRun : SourceRemoveNodeClockStep intervals reverse index before.heap middle := by simpa [actual] using head
    have first := sourceRemoveNodeClockStep_graphFrame storage headRun
    have history := sourceRemoveNodeClockStep_history storage headRun
    exact graphPayloadFrame_trans first (ih (maintainedHistory_projection storage history) rfl)

theorem sourceReverseDelete_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat}
    {key : Int} (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : dictionaryDelete before.heap (.reference reverse) key = some after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : reverse = clock.reverseAddress := Value.reference.inj clock.reverseReference
  have owned : before.owners reverse = some .reverseDictionary := by simpa [same] using clock.reverseOwned
  exact graphDictionaryDelete_frame owned (by simp [GraphPayloadRegion]) run

theorem sourceVirtualTreeRemoveEdge_graphFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree root node root after) : GraphPayloadFrame before ⟨after, before.owners⟩ := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | virtualErase header virtual rootRead present erase =>
      obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at erase
      exact graphArrayRemove_frame owned (by simp [GraphPayloadRegion]) erase
    | real header different => exact False.elim (different rfl)

theorem sourceRemoveNodeDfs_graphFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRemoveNodeDfsRun tree children intervals reverse node before after) : GraphPayloadFrame before after := by
  cases run with
  | @remove edgeHeap nodeRemoved loopHeap firstDeleted secondDeleted afterHeap edgeRoot limitRoot firstRoot secondRoot startEnd limitEnd firstEnd secondEnd startCell limitCell firstCell secondCell edgeArgument edge treeNode startLookup startRead limitRootRead limitLookup limitRead loop firstRootRead firstLookup firstRead firstDelete secondRootRead secondLookup secondRead secondDelete intervalDelete =>
    have first := sourceVirtualTreeRemoveEdge_graphFrame storage edge
    have edgeStorage := sourceTreeRemoveEdge_maintained storage edge
    have second := sourceTreeRemoveNode_graphFrame edgeStorage treeNode
    have nodeStorage := sourceTreeRemoveNode_maintained edgeStorage treeNode
    have third := sourceRemoveNodeRangeLoop_graphFrame nodeStorage loop
    have loopStorage := maintainedHistory_projection nodeStorage (sourceRemoveNodeRangeLoop_history nodeStorage loop)
    have fourth := sourceReverseDelete_graphFrame loopStorage firstDelete
    have firstStorage := maintainedHistory_projection loopStorage (sourceReverseDelete_history loopStorage firstDelete)
    have fifth := sourceReverseDelete_graphFrame firstStorage secondDelete
    have secondStorage := maintainedHistory_projection firstStorage (sourceReverseDelete_history firstStorage secondDelete)
    obtain ⟨clock⟩ := secondStorage.core.clock
    have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
    have owned : nodeRemoved.owners intervals = some .intervalDictionary := by simpa [same] using clock.intervalOwned
    have sixth := graphDictionaryDelete_frame (before := ⟨secondDeleted, nodeRemoved.owners⟩) owned (by simp [GraphPayloadRegion]) intervalDelete
    exact graphPayloadFrame_trans first (graphPayloadFrame_trans second (graphPayloadFrame_trans third
      (graphPayloadFrame_trans fourth (graphPayloadFrame_trans fifth sixth))))


end LNF.Reducible.DfsD3

module

public import LNF.Reducible.SourceNodeClockPayloadPrimitives

public section

/-! Actual default Tree node/virtual-edge methods protect clock dictionaries
    and every owned interval row on the SAME heap. Frames come from source
    receivers and allocation freshness, never a desired clock after-state. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeAddNode_clockPayloadFrame {before after : OwnedHeap} {tree children intervals reverse graph cell : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) : StoredRegionFrame before after (fun role => role.isTree = false) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap, allocated.owners⟩ := .store allocate childAssign
    have first := nodeTree_clockFrame_store storage.core.live (childRegistry_dictionaryOwned storage.core.children)
      rfl childRun
    have childStorage := maintainedStorage_childStore storage childRun
    have parentOwner := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have second := nodeTree_clockFrame_write parentOwner rfl parentAssign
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
    have third := nodeTree_clockFrame_append owned rfl append
    exact storedRegionFrame_trans first (storedRegionFrame_trans second third)


theorem sourceVirtualTreeAddEdge_clockPayloadFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree root node root after) : StoredRegionFrame before ⟨after, before.owners⟩ (fun role => role.isTree = false) := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
    rw [reference] at append
    exact nodeTree_clockFrame_append owned rfl append
  | realReturn different body depthFalse checkFalse => exact False.elim (different rfl)



theorem sourceTreeRemoveNode_clockPayloadFrame {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) : StoredRegionFrame before after (fun role => role.isTree = false) := by
  cases run with
  | @remove childHeap parentHeap afterHeap parents root rootChildren guard childField childDelete parentField parentDelete successors rootRead rootList erase depthFalse checkFalse =>
    have childOwned := treeFieldRegistry_readOwner (role := .childDictionary) storage.core.fields (by decide) childField
    have first := nodeTree_clockFrame_delete childOwned rfl childDelete
    have childStorage := maintainedStorage_childDelete storage childDelete
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) parentField
    have second := nodeTree_clockFrame_delete parentOwned rfl parentDelete
    obtain ⟨entries, order, typed⟩ := dictionaryDelete_beforeType parentDelete
    have parentStorage := maintainedStorage_otherDelete childStorage typed parentOwned MaintainedAuxiliaryRole.parent parentDelete
    have rootInteger : ∃ key, root = .integer key := by
      cases root <;> simp_all [readSubscript]
    obtain ⟨key, rootEq⟩ := rootInteger
    rw [rootEq] at rootList
    obtain ⟨address, values, reference, owned, actual⟩ := parentStorage.core.children.cells _ _ rootList
    rw [reference] at erase
    have third := nodeTree_clockFrame_remove owned rfl erase
    exact storedRegionFrame_trans first (storedRegionFrame_trans second third)


theorem sourceVirtualTreeRemoveEdge_clockPayloadFrame {before : OwnedHeap} {after : Heap} {tree children intervals reverse graph : Nat} {root node : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeRemoveEdgeRun before.heap tree root node root after) : StoredRegionFrame before ⟨after, before.owners⟩ (fun role => role.isTree = false) := by
  cases run with
  | returned body depthFalse checkFalse =>
    cases body with
    | virtualSkip => exact fun _ _ _ _ => ⟨rfl, rfl⟩
    | virtualErase header virtual rootRead present erase =>
      obtain ⟨address, reference, owned⟩ := storage.core.fields.fields "root_succ" .rootChildren (by decide) _ rootRead
      rw [reference] at erase
      exact nodeTree_clockFrame_remove owned rfl erase
    | real header different => exact False.elim (different rfl)


end LNF.Reducible.DfsD3

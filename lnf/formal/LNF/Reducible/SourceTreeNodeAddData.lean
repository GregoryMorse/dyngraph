module

public import LNF.Reducible.SourceNodePayloadPrimitives

public section

/-! Actual default Tree.add_node computes fresh child/parent payloads and
    appends to the virtual-root child row. BEFORE data and indexed ownership
    supply row separation; no desired output, after frame or metadata input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeAddNode_data {before after : OwnedHeap} {tree children intervals reverse graph cell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (rootData : childData root = some rootValues)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (snapshotListDataSet childData node []) root (rootValues ++ [.integer node])) (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then some (.integer root) else parentData current) (parentOrder ++ [node])) ∧
      after.heap roots = before.heap roots ∧ after.heap tree = before.heap tree := by
  obtain ⟨attributes,attributeOrder,typedTree⟩ := treeTyped
  have treeFrame := maintainedHistory_attributeFrame typedTree (sourceTreeAddNode_history storage run)
  have parentsOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
  have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rootsRead
  have dictionaryDifferent : children ≠ parents := storage_roles_separate before.owners children parents _ _
    (childRegistry_dictionaryOwned storage.core.children) parentsOwned (by decide)
  have nodeDifferent : node ≠ root := by intro same; rw [same,rootData] at childAbsent; cases childAbsent
  cases run with
  | @add allocated childHeap parentHeap afterHeap rhsRoot appendRoot rootChildren actualParents allocate actualRoot childField childAssign actualParent parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have allocation := allocateOwned_existingObjects allocate
    have actualRootRead := (existingObjects_attribute allocation typedTree "virtual_root").trans rootRead
    have rootEqual : rhsRoot = .integer root := Option.some.inj (actualRoot.symm.trans actualRootRead)
    subst rhsRoot
    have actualParentRead := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans
      ((existingObjects_attribute allocation typedTree "pred").trans parentRead)
    have parentEqual : actualParents = parents := Value.reference.inj (Option.some.inj (actualParent.symm.trans actualParentRead))
    subst actualParents
    have initial := snapshotDictionaryLists_existingFrame childrenView allocation
    have stored := snapshotDictionaryLists_store initial (allocateOwned_new_role allocate).2 childAssign
    have keyAbsent : initial.entries node = none := (initial.absent node).mpr childAbsent
    have childView : SnapshotDictionaryLists childHeap children (snapshotListDataSet childData node []) (childOrder ++ [node]) := by
      simpa only [keyAbsent,ite_true] using stored
    have parentView := snapshotDictionaryLists_otherWrite childView dictionaryDifferent parentAssign
    have parentCurrent := (dictionaryWrite_addressFrame childAssign (Ne.symm dictionaryDifferent)).trans (allocation _ _ parentTyped)
    have parentResult := dictionaryWrite_dictionary childHeap parentHeap parents parentData parentOrder node (.integer root)
      (parentCurrent.trans parentTyped) parentAssign
    simp only [parentAbsent,ite_eq_left] at parentResult
    have childRun : OwnedArrayStoreRun before (.reference children) node cell (.childList node) [] ⟨childHeap,allocated.owners⟩ := .store allocate childAssign
    have childStorage := maintainedStorage_childStore storage childRun
    have parentOwnerCurrent := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) actualParent
    have parentStorage := maintainedStorage_otherWrite childStorage (parentCurrent.trans parentTyped) parentOwnerCurrent MaintainedAuxiliaryRole.parent parentAssign
    have currentRootRead := (dictionaryWrite_attribute_read _ _ _ _ _ _ _ parentAssign).trans
      ((dictionaryWrite_attribute_read _ _ _ _ _ _ _ childAssign).trans actualRootRead)
    have appendRootEqual : appendRoot = .integer root := Option.some.inj (rootAgain.symm.trans currentRootRead)
    subst appendRoot
    have currentRootData : snapshotListDataSet childData node [] root = some rootValues := by
      simpa only [snapshotListDataSet,Ne.symm nodeDifferent,ite_false] using rootData
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead parentView currentRootData
    have rootChildrenEqual : rootChildren = .reference rootCell := Option.some.inj (rootList.symm.trans rootCellRead)
    subst rootChildren
    have finalChild := snapshotChildLists_append parentStorage.core.children parentView currentRootData rootCellRead append
    have finalParents := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ parentResult
    have rootsCurrent := (dictionaryWrite_array_frame ((dictionaryWrite_array_frame ((allocation _ _ rootsTyped).trans rootsTyped) childAssign).trans
      ((allocation _ _ rootsTyped).trans rootsTyped)) parentAssign).trans (dictionaryWrite_array_frame ((allocation _ _ rootsTyped).trans rootsTyped) childAssign)
    have rootsInParent : parentHeap roots = some (.array rootsValues) := rootsCurrent.trans ((allocation _ _ rootsTyped).trans rootsTyped)
    obtain ⟨actualRootCell,values,reference,rootCellOwned,array⟩ := parentStorage.core.children.cells root (.reference rootCell) rootCellRead
    have cellEqual : rootCell = actualRootCell := Value.reference.inj reference
    rw [← cellEqual] at rootCellOwned
    have currentRootsOwned := (allocateOwned_old_frame storage.core.live rootsOwned allocate).2.trans rootsOwned
    have different : roots ≠ rootCell := storage_roles_separate allocated.owners roots rootCell _ _ currentRootsOwned rootCellOwned (by intro equal; cases equal)
    have appendResult : afterHeap = replaceObject parentHeap rootCell (.array (rootValues ++ [.integer node])) := by
      simpa only [arrayAppend,rootCellTyped,Option.some.injEq] using append.symm
    have finalRoots : afterHeap roots = parentHeap roots := by rw [appendResult]; exact replaceObject_other _ _ _ _ different
    exact ⟨finalChild,finalParents.trans parentResult,finalRoots.trans (rootsCurrent.trans (allocation _ _ rootsTyped)),treeFrame⟩

end LNF.Reducible.DfsD3

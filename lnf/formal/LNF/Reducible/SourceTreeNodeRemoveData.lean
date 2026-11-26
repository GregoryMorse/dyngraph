module

public import LNF.Reducible.SourceTreeNodeAddData

public section

/-! Actual default Tree.remove_node payload effects and original fresh-node
    child/parent/list recovery. Row addresses are chosen from current data;
    restore may have allocated new rows. Whole caller/clock scope is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotDictionaryLists_otherDelete {heap after : Heap} {dictionary target : Nat} {key : Int}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap dictionary data order) (different : dictionary ≠ target)
    (erase : dictionaryDelete heap (.reference target) key = some after) : SnapshotDictionaryLists after dictionary data order := by
  apply snapshotDictionaryLists_ofRaw ((dictionaryDelete_addressFrame erase different).trans view.typed) view.absent
  intro current value read
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells current value read
  exact ⟨cell,values,reference,(sourceLnfDictionaryMutation_arrayFrame typed (dictionaryDelete_mutation erase)).trans typed,actual⟩

theorem sourceTreeRemoveNode_data {before after : OwnedHeap} {tree children intervals reverse graph parents roots : Nat}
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
    (differentNode : node ≠ root) (rootData : childData root = some rootValues)
    (run : SourceDefaultTreeRemoveNodeRun tree children node before after) :
    SnapshotDictionaryLists after.heap children
      (snapshotListDataSet (fun current => if current = node then none else childData current) root (rootValues.erase (.integer node))) (childOrder.erase node) ∧
      after.heap parents = some (.dictionary (fun current => if current = node then none else parentData current) (parentOrder.erase node)) ∧
      after.heap roots = before.heap roots ∧ after.heap tree = before.heap tree := by
  obtain ⟨attributes,attributeOrder,typedTree⟩ := treeTyped
  have treeFrame := maintainedHistory_attributeFrame typedTree (sourceTreeRemoveNode_history storage run)
  have parentsOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentRead
  have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rootsRead
  have dictionaryDifferent : children ≠ parents := storage_roles_separate before.owners children parents _ _
    (childRegistry_dictionaryOwned storage.core.children) parentsOwned (by decide)
  cases run with
  | @remove childHeap parentHeap afterHeap actualParents actualRoot rootChildren guard childField childDelete actualParent parentDelete successors actualRootRead rootList erase depthFalse checkFalse =>
    have childTree := dictionaryMutation_attributeObjectFrame typedTree (dictionaryDelete_mutation childDelete)
    have actualParentRead : readAttribute childHeap (.reference tree) "pred" = some (.reference parents) := by
      simpa only [readAttribute,childTree] using parentRead
    have parentEqual : actualParents = parents := Value.reference.inj (Option.some.inj (actualParent.symm.trans actualParentRead))
    subst actualParents
    have childView := snapshotDictionaryLists_delete childrenView childDelete
    have parentView := snapshotDictionaryLists_otherDelete childView dictionaryDifferent parentDelete
    have parentCurrent := dictionaryDelete_addressFrame childDelete (Ne.symm dictionaryDifferent)
    have parentResult : parentHeap parents = some (.dictionary (fun current => if current = node then none else parentData current) (parentOrder.erase node)) := by
      rw [dictionaryDelete_result (parentCurrent.trans parentTyped) parentDelete]
      exact replaceObject_at _ _ _
    have childStorage := maintainedStorage_childDelete storage childDelete
    have parentOwnerCurrent := treeFieldRegistry_readOwner (role := .parentDictionary) childStorage.core.fields (by decide) actualParent
    have parentStorage := maintainedStorage_otherDelete childStorage (parentCurrent.trans parentTyped) parentOwnerCurrent MaintainedAuxiliaryRole.parent parentDelete
    have parentTree := dictionaryMutation_attributeObjectFrame (childTree.trans typedTree) (dictionaryDelete_mutation parentDelete)
    have currentRootRead : readAttribute parentHeap (.reference tree) "virtual_root" = some (.integer root) := by
      simpa only [readAttribute,parentTree,childTree] using rootRead
    have rootEqual : actualRoot = .integer root := Option.some.inj (actualRootRead.symm.trans currentRootRead)
    subst actualRoot
    have currentRootData : (fun current => if current = node then none else childData current) root = some rootValues := by
      simpa only [Ne.symm differentNode,ite_false] using rootData
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead parentView currentRootData
    have rootChildrenEqual : rootChildren = .reference rootCell := Option.some.inj (rootList.symm.trans rootCellRead)
    subst rootChildren
    have finalChild := snapshotChildLists_remove parentStorage.core.children parentView currentRootData rootCellRead erase
    have finalParents := arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ parentResult
    have rootsFirst := sourceLnfDictionaryMutation_arrayFrame rootsTyped (dictionaryDelete_mutation childDelete)
    have rootsSecond := sourceLnfDictionaryMutation_arrayFrame (rootsFirst.trans rootsTyped) (dictionaryDelete_mutation parentDelete)
    obtain ⟨actualRootCell,values,reference,rootCellOwned,array⟩ := parentStorage.core.children.cells root (.reference rootCell) rootCellRead
    have cellEqual : rootCell = actualRootCell := Value.reference.inj reference
    rw [← cellEqual] at rootCellOwned
    have different : roots ≠ rootCell := storage_roles_separate before.owners roots rootCell _ _ rootsOwned rootCellOwned (by intro equal; cases equal)
    have finalRoots : afterHeap roots = parentHeap roots := by
      simp only [arrayRemove,rootCellTyped] at erase
      split at erase
      · rw [← Option.some.inj erase]
        exact replaceObject_other _ _ _ _ different
      · cases erase
    exact ⟨finalChild,finalParents.trans parentResult,finalRoots.trans (rootsSecond.trans rootsFirst),treeFrame⟩

end LNF.Reducible.DfsD3

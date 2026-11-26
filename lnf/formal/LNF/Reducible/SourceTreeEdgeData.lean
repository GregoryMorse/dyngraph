module

public import LNF.Reducible.SourceTreeConstructorConsistency

public section

/-! Partial native child/parent payloads are outputs of the actual edge branches.
    Virtual insertion appends only root_succ; real insertion erases the first
    virtual child occurrence, appends to the source row and writes its parent. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def snapshotAddEdgeChildren (children : Int → Option (List Value))
    (root source target : Int) (rootValues sourceValues : List Value) : Int → Option (List Value) :=
  if source = root then children else
    snapshotListDataSet (snapshotListDataSet children root (rootValues.erase (.integer target)))
      source (sourceValues ++ [.integer target])

@[expose] def snapshotAddEdgeParents (parents : Int → Option Value) (root source target : Int) : Int → Option Value :=
  if source = root then parents else fun key => if key = target then some (.integer source) else parents key

theorem snapshotChildLists_rootAppendFrame {before : OwnedHeap} {after : Heap}
    {children roots : Nat} {data : Int → Option (List Value)} {order : List Int}
    {rootValues : List Value} {target : Int}
    (registry : ChildCellRegistry before (.reference children))
    (view : SnapshotDictionaryLists before.heap children data order)
    (rootsOwned : before.owners roots = some .rootChildren)
    (rootsTyped : before.heap roots = some (.array rootValues))
    (append : arrayAppend before.heap (.reference roots) (.integer target) = some after) :
    SnapshotDictionaryLists after children data order := by
  have frame := arrayAppend_roleFrame rootsTyped rootsOwned append
  apply snapshotDictionaryLists_ofRaw
    ((frame children .childDictionary (childRegistry_dictionaryOwned registry) (by decide)).trans view.typed) view.absent
  intro key value row
  obtain ⟨cell,values,reference,typed,actual⟩ := view.cells key value row
  have read : readSubscript before.heap (.reference children) (.integer key) = some value := by
    simp only [readSubscript,view.typed]
    exact row
  obtain ⟨found,_,same,owned,_⟩ := registry.cells key value read
  have equal : found = cell := Value.reference.inj (same.symm.trans reference)
  subst found
  exact ⟨cell,values,reference,(frame cell (.childList key) owned (by intro impossible; cases impossible)).trans typed,actual⟩

theorem treeAddCore_data {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents roots : Nat} {source target root : Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues sourceValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData source = some sourceValues)
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) :
    parentData target = some (.integer root) ∧
    SnapshotDictionaryLists after children (snapshotAddEdgeChildren childData root source target rootValues sourceValues) childOrder ∧
    after parents = some (.dictionary (snapshotAddEdgeParents parentData root source target) parentOrder) := by
  have headerGuard : ∀ header : TreeAddHeader before.heap (.reference tree) target root,
      parentData target = some (.integer root) := by
    intro header
    have same : header.parentDictionary = .reference parents := Option.some.inj (header.parentRead.symm.trans parentField)
    simpa only [same,readSubscript,parentTyped] using header.unparented
  cases run with
  | @virtualAppend rootChildren finalHeap header virtual actualRoots append =>
    have same : rootChildren = .reference roots := Option.some.inj (actualRoots.symm.trans rootsField)
    -- The field result fixes the receiver used by the executed append.
    rw [same] at append
    have rootsOwned := treeFieldRegistry_readOwner (role := .rootChildren) storage.core.fields (by decide) rootsField
    have childResult := snapshotChildLists_rootAppendFrame storage.core.children view rootsOwned rootsTyped append
    have parentResult := (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ parentTyped).trans parentTyped
    exact ⟨headerGuard header,by simpa only [snapshotAddEdgeChildren,virtual,ite_true] using childResult,
      by simpa only [snapshotAddEdgeParents,virtual,ite_true] using parentResult⟩
  | @real successorDictionary rootChildren sourceChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have dictionarySame : successorDictionary = .reference children := Option.some.inj (successorRead.symm.trans successorField)
    subst successorDictionary
    obtain ⟨rootCell,rootCellRead,rootCellTyped⟩ := snapshotDictionaryLists_dataRead view rootData
    have rootSame : rootChildren = .reference rootCell := Option.some.inj (rootRead.symm.trans rootCellRead)
    subst rootChildren
    have removed := snapshotChildLists_remove storage.core.children view rootData rootCellRead erase
    have removedStorage := maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase)
    have sourceCurrent : snapshotListDataSet childData root (rootValues.erase (.integer target)) source = some sourceValues := by
      simpa only [snapshotListDataSet,nonVirtual,ite_false] using sourceData
    obtain ⟨sourceCell,sourceCellRead,sourceCellTyped⟩ := snapshotDictionaryLists_dataRead removed sourceCurrent
    have sourceSame : sourceChildren = .reference sourceCell := Option.some.inj (childrenRead.symm.trans sourceCellRead)
    subst sourceChildren
    have appended := snapshotChildLists_append removedStorage.core.children removed sourceCurrent sourceCellRead append
    have currentParentField := (arrayMutation_attribute_read _ _ (arrayAppend_mutation _ _ _ _ append) (.reference tree) "pred").trans
      ((arrayMutation_attribute_read _ _ (arrayRemove_mutation _ _ _ _ erase) (.reference tree) "pred").trans parentField)
    have parentSame : dictionary = .reference parents := Option.some.inj (parentRead.symm.trans currentParentField)
    subst dictionary
    have parentsOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
    have different : children ≠ parents := storage_roles_separate before.owners children parents _ _
      (childRegistry_dictionaryOwned storage.core.children) parentsOwned (by decide)
    have childResult := snapshotDictionaryLists_otherWrite appended different assign
    have firstParent := (arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ parentTyped).trans parentTyped
    have secondParent := (arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ firstParent).trans firstParent
    have guard := headerGuard header
    have parentResult := dictionaryWrite_dictionary _ _ parents parentData parentOrder target (.integer source) secondParent assign
    simp only [guard,Option.some_ne_none,ite_false] at parentResult
    exact ⟨guard,by simpa only [snapshotAddEdgeChildren,nonVirtual,ite_false] using childResult,
      by simpa only [snapshotAddEdgeParents,nonVirtual,ite_false] using parentResult⟩

theorem sourceTreeAddEdge_data {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents roots : Nat} {source target root : Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues sourceValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData source = some sourceValues)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    parentData target = some (.integer root) ∧
    SnapshotDictionaryLists after children (snapshotAddEdgeChildren childData root source target rootValues sourceValues) childOrder ∧
    after parents = some (.dictionary (snapshotAddEdgeParents parentData root source target) parentOrder) := by
  have core : TreeAddCoreRun before.heap (.reference tree) source target root after := by
    cases run with
    | virtualReturn header virtual rootRead append => exact .virtualAppend header virtual rootRead append
    | realReturn different body depthFalse checkFalse => exact body
  exact treeAddCore_data storage successorField parentField rootsField parentTyped rootsTyped view rootData sourceData core

end LNF.Reducible.DfsD3

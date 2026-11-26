module

public import LNF.Reducible.SourceWholeRebuildCompletedPosts
import LNF.Reducible.SourceDfsRegisteredRowKeys

public section

/-! Actual descent creates a native child row and assigns its exact parent.
    Parent dictionary typing comes from the executed node assignment. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceTreeAddNode_parentDictionaryView {before after : OwnedHeap}
    {tree children cell : Nat} {node : Int}
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    Nonempty (ParentDictionaryView after.heap (.reference tree)) := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    obtain ⟨entries,order,typed⟩ := dictionaryWrite_beforeType parentAssign
    let view : ParentDictionaryView childHeap (.reference tree) := ⟨parents,entries,order,typed,parentField⟩
    exact ⟨parentDictionary_afterArray (parentDictionary_afterWrite view node root parentAssign)
      (arrayAppend_mutation _ _ _ _ append)⟩

private theorem addCore_childDictionaryFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : TreeAddCoreRun before.heap (.reference tree) source target root after) :
    after children = before.heap children := by
  obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
  have same : address = children := Value.reference.inj reference.symm
  subst address
  cases run with
  | virtualAppend header virtual rootRead append =>
    exact arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ typed
  | @real successorDictionary rootChildren currentChildren dictionary h1 h2 finalHeap header nonVirtual successorRead rootRead erase childrenRead append parentRead assign =>
    have first := arrayMutation_dictionary _ _ (arrayRemove_mutation _ _ _ _ erase) _ _ _ typed
    have second := arrayMutation_dictionary _ _ (arrayAppend_mutation _ _ _ _ append) _ _ _ (first.trans typed)
    have current := maintainedStorage_array (maintainedStorage_array storage (arrayRemove_mutation _ _ _ _ erase))
      (arrayAppend_mutation _ _ _ _ append)
    obtain ⟨parent,parentReference,parentOwned⟩ := current.core.fields.fields "pred" .parentDictionary (by decide) dictionary parentRead
    rw [parentReference] at assign
    exact (dictionaryWrite_other_owner_frame parentOwned owned (by decide) assign).trans (second.trans first)

theorem sourceTreeAddEdge_childDictionaryFrame {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph : Nat} {source target root : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    after children = before.heap children := by
  cases run with
  | virtualReturn header virtual rootRead append =>
    exact addCore_childDictionaryFrame storage (.virtualAppend header virtual rootRead append)
  | realReturn different body depthFalse checkFalse => exact addCore_childDictionaryFrame storage body

theorem sourceTreeAddEdge_parentRow {heap after : Heap} {tree : Nat} {source target root : Int}
    (view : ParentDictionaryView heap (.reference tree))
    (run : SourceDefaultTreeAddEdgeRun heap tree source target root after) :
    ∃ parents entries order,
      readAttribute after (.reference tree) "pred" = some (.reference parents) ∧
      after parents = some (.dictionary entries order) ∧
      readSubscript after (.reference parents) (.integer target) = some (.integer source) := by
  have core : TreeAddCoreRun heap (.reference tree) source target root after := by
    cases run with
    | virtualReturn header virtual rootRead append => exact .virtualAppend header virtual rootRead append
    | realReturn different body depthFalse checkFalse => exact body
  obtain ⟨next,same,contents⟩ := treeAddCore_parent source target root view core
  exact ⟨next.address,next.entries,next.order,next.fieldRead,next.dictionary,
    (parentDictionary_lookup next target).trans (by simpa using contents target)⟩

theorem sourceRebuildDescend_childParentRows {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ cell values parents entries order,
      readSubscript after.heap (.reference children) (.integer child) = some (.reference cell) ∧
      after.owners cell = some (.childList child) ∧
      after.heap cell = some (.array values) ∧
      readAttribute after.heap (.reference tree) "pred" = some (.reference parents) ∧
      after.heap parents = some (.dictionary entries order) ∧
      readSubscript after.heap (.reference parents) (.integer child) = some (.integer parent) := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    have nodeRead := sourceTreeAddNode_rowKey storage treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    obtain ⟨view⟩ := sourceTreeAddNode_parentDictionaryView treeNode
    obtain ⟨parents,parentEntries,parentOrder,parentField,parentTyped,parentRead⟩ := sourceTreeAddEdge_parentRow view treeEdge
    have edgeDictionary := sourceTreeAddEdge_childDictionaryFrame nodeStorage treeEdge
    have edgeRead : readSubscript edgeHeap (.reference children) (.integer child) = some (.reference childCell) :=
      by simpa only [readSubscript,edgeDictionary] using nodeRead
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    obtain ⟨childAddress,childEntries,childOrder,childReference,childTyped,childOwned⟩ := edgeStorage.core.children.dictionary
    have same : childAddress = children := Value.reference.inj childReference.symm
    subst childAddress
    have firstChildTyped := sourceRebuildTuplePush_dictionaryFrame childTyped parentPush
    have firstChildFrame := firstChildTyped.trans childTyped.symm
    have secondChildTyped := sourceRebuildTuplePush_dictionaryFrame firstChildTyped childPush
    have secondChildFrame := secondChildTyped.trans firstChildTyped.symm
    have finalRead : readSubscript after.heap (.reference children) (.integer child) = some (.reference childCell) :=
      by simpa only [readSubscript,secondChildFrame,firstChildFrame] using edgeRead
    have firstParentTyped := sourceRebuildTuplePush_dictionaryFrame parentTyped parentPush
    have firstParentFrame := firstParentTyped.trans parentTyped.symm
    have secondParentTyped := sourceRebuildTuplePush_dictionaryFrame firstParentTyped childPush
    have secondParentFrame := secondParentTyped.trans firstParentTyped.symm
    have finalParentRead : readSubscript after.heap (.reference parents) (.integer child) = some (.integer parent) :=
      by simpa only [readSubscript,secondParentFrame,firstParentFrame] using parentRead
    have parentHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have pushedStorage := maintainedHistory_projection edgeStorage parentHistory
    have childHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) childPush
    have finalStorage := maintainedHistory_projection pushedStorage childHistory
    obtain ⟨attributes,keys,attributeTyped⟩ := edgeStorage.core.fields.attributes
    have firstAttributeFrame := maintainedHistory_attributeFrame attributeTyped parentHistory
    have secondAttributeFrame := maintainedHistory_attributeFrame (firstAttributeFrame.trans attributeTyped) childHistory
    have finalParentField : readAttribute after.heap (.reference tree) "pred" = some (.reference parents) :=
      by simpa only [readAttribute,secondAttributeFrame,firstAttributeFrame] using parentField
    obtain ⟨address,values,reference,owned,typed⟩ := finalStorage.core.children.cells child _ finalRead
    have same : address = childCell := Value.reference.inj reference.symm
    subst address
    exact ⟨childCell,values,parents,parentEntries,parentOrder,finalRead,owned,typed,finalParentField,
      secondParentFrame.trans (firstParentFrame.trans parentTyped),finalParentRead⟩

end LNF.Reducible.DfsD3

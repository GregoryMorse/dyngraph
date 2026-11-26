module

public import LNF.Reducible.SourceRebuildChildParentRows
import LNF.Reducible.SourceDfsOldRowKeys

public section

/-! Actual descent preserves existing child keys and integer parent domains.
    Replacing the descended child's row uses its derived exact parent binding. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure SourceRebuildTreeRowDomain (heap : Heap) (tree children : Nat) (node : Int) : Prop where
  childKey : ∃ value, readSubscript heap (.reference children) (.integer node) = some value
  parentRow : ∃ view : ParentDictionaryView heap (.reference tree),
    ∃ parent : Int, view.entries node = some (.integer parent)

theorem sourceTreeAddNode_oldParentRow {before after : OwnedHeap}
    {tree children intervals reverse graph cell : Nat} {node candidate : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : ParentDictionaryView before.heap (.reference tree))
    (different : candidate ≠ node)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    ∃ next : ParentDictionaryView after.heap (.reference tree),
      next.address = view.address ∧ next.entries candidate = view.entries candidate := by
  cases run with
  | @add allocated childHeap parentHeap afterHeap root appendRoot rootChildren parents allocate rhsRoot childField childAssign parentField parentAssign depthFalse successors rootAgain rootList append checkFalse =>
    have allocatedDictionary := (allocateOwned_existingObjects allocate _ _ view.dictionary).trans view.dictionary
    obtain ⟨attributes,keys,attributeTyped⟩ := storage.core.fields.attributes
    have allocatedAttributes := allocateOwned_existingObjects allocate _ _ attributeTyped
    have allocatedField : readAttribute allocated.heap (.reference tree) "pred" = some (.reference view.address) :=
      by simpa only [readAttribute,allocatedAttributes] using view.fieldRead
    have allocatedStorage := maintainedStorage_allocate storage allocate
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) allocatedStorage.core.fields (by decide) allocatedField
    have childOwned := childRegistry_dictionaryOwned allocatedStorage.core.children
    have childDictionaryFrame := dictionaryWrite_other_owner_frame childOwned parentOwned (by decide) childAssign
    have childFieldFrame := dictionaryWrite_attribute_read _ _ _ _ _ (.reference tree) "pred" childAssign
    let childView : ParentDictionaryView childHeap (.reference tree) :=
      ⟨view.address,view.entries,view.order,childDictionaryFrame.trans allocatedDictionary,
        childFieldFrame.trans allocatedField⟩
    have same : parents = view.address := Value.reference.inj (Option.some.inj (parentField.symm.trans childView.fieldRead))
    subst parents
    let written := parentDictionary_afterWrite childView node root parentAssign
    let next := parentDictionary_afterArray written (arrayAppend_mutation _ _ _ _ append)
    exact ⟨next,rfl,by simp [next,written,parentDictionary_afterArray,parentDictionary_afterWrite,childView,different]⟩

theorem sourceTreeAddEdge_oldParentRow {heap after : Heap} {tree : Nat}
    {source target root candidate : Int}
    (view : ParentDictionaryView heap (.reference tree))
    (different : candidate ≠ target)
    (run : SourceDefaultTreeAddEdgeRun heap tree source target root after) :
    ∃ next : ParentDictionaryView after (.reference tree),
      next.address = view.address ∧ next.entries candidate = view.entries candidate := by
  have core : TreeAddCoreRun heap (.reference tree) source target root after := by
    cases run with
    | virtualReturn header virtual rootRead append => exact .virtualAppend header virtual rootRead append
    | realReturn nonvirtual body depthFalse checkFalse => exact body
  obtain ⟨next,same,contents⟩ := treeAddCore_parent source target root view core
  exact ⟨next,same,by simpa [different] using contents candidate⟩

theorem sourceRebuildTuplePush_treeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {node candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  obtain ⟨address,entries,order,reference,typed,owned⟩ := storage.core.children.dictionary
  have same : address = children := Value.reference.inj reference.symm
  subst address
  have childTyped := sourceRebuildTuplePush_dictionaryFrame typed run
  have childFrame := childTyped.trans typed.symm
  obtain ⟨value,childRead⟩ := domain.childKey
  obtain ⟨view,parent,parentEntry⟩ := domain.parentRow
  have parentTyped := sourceRebuildTuplePush_dictionaryFrame view.dictionary run
  have history := sourceRebuildTuplePush_history (tree := tree) (children := children)
    (intervals := intervals) (reverse := reverse) (graph := graph) run
  obtain ⟨attributes,keys,attributeTyped⟩ := storage.core.fields.attributes
  have attributeFrame := maintainedHistory_attributeFrame attributeTyped history
  let nextView : ParentDictionaryView after.heap (.reference tree) :=
    ⟨view.address,view.entries,view.order,parentTyped,by simpa only [readAttribute,attributeFrame] using view.fieldRead⟩
  exact ⟨⟨value,by simpa only [readSubscript,childFrame] using childRead⟩,⟨nextView,parent,parentEntry⟩⟩

theorem sourceRebuildDescend_existingRowDomains {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain before.heap tree children candidate)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceRebuildTreeRowDomain after.heap tree children candidate := by
  by_cases same : candidate = child
  · subst candidate
    obtain ⟨cell,values,parents,entries,order,childRead,childOwned,childTyped,parentField,parentTyped,parentRead⟩ :=
      sourceRebuildDescend_childParentRows storage run
    let view : ParentDictionaryView after.heap (.reference tree) := ⟨parents,entries,order,parentTyped,parentField⟩
    exact ⟨⟨.reference cell,childRead⟩,⟨view,parent,(parentDictionary_lookup view child).symm.trans parentRead⟩⟩
  · cases run with
    | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
      obtain ⟨value,childRead⟩ := domain.childKey
      have nodeChildFrame := sourceTreeAddNode_oldRowKey storage same treeNode
      have nodeChildRead := nodeChildFrame.trans childRead
      obtain ⟨view,oldParent,parentEntry⟩ := domain.parentRow
      obtain ⟨nodeView,nodeAddress,nodeParentFrame⟩ := sourceTreeAddNode_oldParentRow storage view same treeNode
      obtain ⟨edgeView,edgeAddress,edgeParentFrame⟩ := sourceTreeAddEdge_oldParentRow nodeView same treeEdge
      have nodeStorage := sourceTreeAddNode_maintained storage treeNode
      have edgeChildFrame := sourceTreeAddEdge_childDictionaryFrame nodeStorage treeEdge
      have edgeDomain : SourceRebuildTreeRowDomain edgeHeap tree children candidate :=
        ⟨⟨value,by simpa only [readSubscript,edgeChildFrame] using nodeChildRead⟩,
          ⟨edgeView,oldParent,edgeParentFrame.trans (nodeParentFrame.trans parentEntry)⟩⟩
      have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
      have pushedDomain := sourceRebuildTuplePush_treeRowDomain edgeStorage edgeDomain parentPush
      have pushHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
        (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
      have pushedStorage := maintainedHistory_projection edgeStorage pushHistory
      exact sourceRebuildTuplePush_treeRowDomain pushedStorage pushedDomain childPush

theorem sourceRebuildTreeRowDomain_ownedReads {state : OwnedHeap}
    {tree children intervals reverse graph : Nat} {node : Int}
    (storage : MaintainedBackendStorage state tree children intervals reverse graph)
    (domain : SourceRebuildTreeRowDomain state.heap tree children node) :
    ∃ cell values parents parent,
      readSubscript state.heap (.reference children) (.integer node) = some (.reference cell) ∧
      state.owners cell = some (.childList node) ∧ state.heap cell = some (.array values) ∧
      readAttribute state.heap (.reference tree) "pred" = some (.reference parents) ∧
      readSubscript state.heap (.reference parents) (.integer node) = some (.integer parent) := by
  obtain ⟨value,childRead⟩ := domain.childKey
  obtain ⟨cell,values,reference,owned,typed⟩ := storage.core.children.cells node value childRead
  obtain ⟨view,parent,parentEntry⟩ := domain.parentRow
  exact ⟨cell,values,view.address,parent,by simpa only [reference] using childRead,owned,typed,
    view.fieldRead,(parentDictionary_lookup view node).trans parentEntry⟩

end LNF.Reducible.DfsD3

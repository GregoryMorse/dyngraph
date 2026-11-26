module

public import LNF.Reducible.SourceCallerRebuildDecodedRowLayout

public section

/-! Preserve arbitrary old parent entries, including Python None, through
    executed descent at a different child key. No AFTER entry/frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildTuplePush_oldParentEntry {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {node candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : ParentDictionaryView before.heap (.reference tree))
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    ∃ next : ParentDictionaryView after.heap (.reference tree),
      next.address = view.address ∧ next.entries candidate = view.entries candidate := by
  have typed := sourceRebuildTuplePush_dictionaryFrame view.dictionary run
  have history := sourceRebuildTuplePush_history (tree := tree) (children := children)
    (intervals := intervals) (reverse := reverse) (graph := graph) run
  obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
  have frame := maintainedHistory_attributeFrame attributeTyped history
  let next : ParentDictionaryView after.heap (.reference tree) :=
    ⟨view.address,view.entries,view.order,typed,
      by simpa only [readAttribute,frame] using view.fieldRead⟩
  exact ⟨next,rfl,rfl⟩

theorem sourceRebuildDescend_oldParentEntry {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child candidate : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (view : ParentDictionaryView before.heap (.reference tree))
    (different : candidate ≠ child)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    ∃ next : ParentDictionaryView after.heap (.reference tree),
      next.address = view.address ∧ next.entries candidate = view.entries candidate := by
  cases run with
  | @descend nodeAdded parentPushed finalState edgeHeap childCell root treeNode treeEdge parentPush childPush =>
    obtain ⟨nodeView,nodeAddress,nodeEntry⟩ := sourceTreeAddNode_oldParentRow storage view different treeNode
    obtain ⟨edgeView,edgeAddress,edgeEntry⟩ := sourceTreeAddEdge_oldParentRow nodeView different treeEdge
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    obtain ⟨pushedView,pushedAddress,pushedEntry⟩ := sourceRebuildTuplePush_oldParentEntry
      (candidate := candidate) edgeStorage edgeView parentPush
    have pushHistory := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    have pushedStorage := maintainedHistory_projection edgeStorage pushHistory
    obtain ⟨next,nextAddress,nextEntry⟩ := sourceRebuildTuplePush_oldParentEntry
      (candidate := candidate) pushedStorage pushedView childPush
    exact ⟨next,nextAddress.trans (pushedAddress.trans (edgeAddress.trans nodeAddress)),
      nextEntry.trans (pushedEntry.trans (edgeEntry.trans nodeEntry))⟩

end LNF.Reducible.DfsD3

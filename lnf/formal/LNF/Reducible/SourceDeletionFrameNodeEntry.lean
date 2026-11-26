module

public import LNF.Reducible.SourceDeletionFrameNodeMemory

public section

/-! Actual entry/pending writes preserve original u values and derive current
    cursor owners through source allocations. No future frame label premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionEntry_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited frame : Nat}
    {node time nextTime : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) : DeletionFrameNodeMemory after frames := by
  cases run with
  | ready => exact memory
  | enter read clock membership storeMode tail storeIterator =>
    have first := sourceDeletionEnterClock_primitives storage clock
    have firstStorage := maintainedHistory_projection storage first
    have firstNodes := deletionFrameNodeMemory_primitives storage memory first
    have second := deletionFrameNodeMemory_noniterWrite firstNodes (by decide) (by decide) storeMode
    have modeEffect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (firstNodes.cursors.owned frame member) storeMode
    have secondStorage := deletionEffect_storage firstStorage modeEffect
    have third := deletionFrameNodeMemory_primitives secondStorage second (sourceDeletionEnteredTail_history secondStorage tail)
    exact deletionFrameNodeMemory_stringWrite third (by decide) (fun _ => sourceDeletionEnteredTail_cursorOwner tail) storeIterator

theorem sourceDeletionPending_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph pred vc ci frame : Nat}
    {source target time : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames) (member : frame ∈ frames)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) : DeletionFrameNodeMemory after frames := by
  cases run with
  | none => exact memory
  | different read clear triggerRead unequal => exact deletionFrameNodeMemory_noniterWrite memory (by decide) (by decide) clear
  | lastChild read clear triggerRead empty highWrite =>
    have first := deletionFrameNodeMemory_noniterWrite memory (by decide) (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (memory.cursors.owned frame member) clear
    exact deletionFrameNodeMemory_primitives (deletionEffect_storage storage effect) first (.array (arraySet_mutation highWrite) (.done _))
  | @locate cleared triggerHeap afterHeap selected child nextTrigger nextRoot root length read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := deletionFrameNodeMemory_noniterWrite memory (by decide) (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (memory.cursors.owned frame member) clear
    have current := deletionEffect_storage storage effect
    have second := deletionFrameNodeMemory_primitives current first (sourceLocateNextTrigger_maintainedHistory current selector)
    have third := deletionFrameNodeMemory_noniterWrite (before := selected) second (by decide) (by decide) storeTrigger
    exact deletionFrameNodeMemory_noniterWrite (before := ⟨triggerHeap,selected.owners⟩) third (by decide) (by decide) storeRoot

end LNF.Reducible.DfsD3

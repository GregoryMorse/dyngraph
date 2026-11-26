module

public import LNF.Reducible.SourceDeletionDecodedFrameMemory

public section

/-! Actual entry/pending writes preserve original u values and derive current
    cursor owners through source allocations. No future frame label premise. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u} {label : N → Int}

theorem sourceDeletionEntry_decodedMemory {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited frame : Nat}
    {node time nextTime : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionDecodedFrameMemory before label frames) (member : frame ∈ frames)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) : DeletionDecodedFrameMemory after label frames := by
  cases run with
  | ready => exact memory
  | enter read clock membership storeMode tail storeIterator =>
    have first := sourceDeletionEnterClock_primitives storage clock
    have firstStorage := maintainedHistory_projection storage first
    have firstNodes := deletionFrameDecodedMemory_primitives storage memory first
    have second := deletionFrameDecodedMemory_noniterWrite firstNodes (by decide) (by decide) storeMode
    have modeEffect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (firstNodes.cursors.owned frame member) storeMode
    have secondStorage := deletionEffect_storage firstStorage modeEffect
    have third := deletionFrameDecodedMemory_primitives secondStorage second (sourceDeletionEnteredTail_history secondStorage tail)
    exact deletionFrameDecodedMemory_stringWrite third (by decide) (fun _ => sourceDeletionEnteredTail_cursorOwner tail) storeIterator

theorem sourceDeletionPending_decodedMemory {before after : OwnedHeap} {tree children intervals reverse graph pred vc ci frame : Nat}
    {source target time : Int} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionDecodedFrameMemory before label frames) (member : frame ∈ frames)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) : DeletionDecodedFrameMemory after label frames := by
  cases run with
  | none => exact memory
  | different read clear triggerRead unequal => exact deletionFrameDecodedMemory_noniterWrite memory (by decide) (by decide) clear
  | lastChild read clear triggerRead empty highWrite =>
    have first := deletionFrameDecodedMemory_noniterWrite memory (by decide) (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (memory.cursors.owned frame member) clear
    exact deletionFrameDecodedMemory_primitives (deletionEffect_storage storage effect) first (.array (arraySet_mutation highWrite) (.done _))
  | @locate cleared triggerHeap afterHeap selected child nextTrigger nextRoot root length read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := deletionFrameDecodedMemory_noniterWrite memory (by decide) (by decide) clear
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) (memory.cursors.owned frame member) clear
    have current := deletionEffect_storage storage effect
    have second := deletionFrameDecodedMemory_primitives current first (sourceLocateNextTrigger_maintainedHistory current selector)
    have third := deletionFrameDecodedMemory_noniterWrite (before := selected) second (by decide) (by decide) storeTrigger
    exact deletionFrameDecodedMemory_noniterWrite (before := ⟨triggerHeap,selected.owners⟩) third (by decide) (by decide) storeRoot

end LNF.Reducible.DfsD3

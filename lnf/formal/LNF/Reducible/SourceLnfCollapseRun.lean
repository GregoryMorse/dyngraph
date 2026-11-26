module

public import LNF.Reducible.SourceLnfCollapsePublish

public section

/-! Entire finite normal collapse: seed rejection before allocations, partial
    scan rejection after actual private effects, and normal body publication/
    return. This proves original-field frames, not loop-body correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLnfCollapseRun (capture : SourceLnfClosureCapture) (head : Int) (seeds : Nat)
    (before : OwnedHeap) : OwnedHeap → Option Nat → Prop where
  | seedReject {values : List Int}
      (read : deletionSetInts before.heap (.reference seeds) = some values)
      (validate : SourceLnfValidateSeedsRun before.heap capture.overlay.intervals head values false) :
      SourceLnfCollapseRun capture head seeds before before none
  | scanReject {values : List Int} {body work : Nat} {bodied started after : OwnedHeap}
      (read : deletionSetInts before.heap (.reference seeds) = some values)
      (validate : SourceLnfValidateSeedsRun before.heap capture.overlay.intervals head values true)
      (allocate : allocateOwned before body (.privateStorage 56) (.set []) = some bodied)
      (copy : SourceLnfSetCopyRun seeds work bodied started)
      (loop : SourceLnfCollapseLoopRun capture head body work started after false) :
      SourceLnfCollapseRun capture head seeds before after none
  | accepted {values : List Int} {body work : Nat} {bodied started searched after : OwnedHeap}
      (read : deletionSetInts before.heap (.reference seeds) = some values)
      (validate : SourceLnfValidateSeedsRun before.heap capture.overlay.intervals head values true)
      (allocate : allocateOwned before body (.privateStorage 56) (.set []) = some bodied)
      (copy : SourceLnfSetCopyRun seeds work bodied started)
      (loop : SourceLnfCollapseLoopRun capture head body work started searched true)
      (publish : SourceLnfCollapsePublishRun capture.overlay head body searched after) :
      SourceLnfCollapseRun capture head seeds before after (some body)

theorem sourceLnfCollapseRun_protect {origin : Heap} {before after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {head : Int} {seeds : Nat} {result : Option Nat}
    (memory : SourceLnfOverlayMemory origin before capture.overlay) (oldFrame : ExistingObjectFrame origin before.heap)
    (run : SourceLnfCollapseRun capture head seeds before after result) :
    ExistingObjectFrame origin after.heap ∧ SourceLnfOverlayMemory origin after capture.overlay := by
  cases run with
  | seedReject => exact ⟨oldFrame, memory⟩
  | scanReject read validate allocate copy loop =>
    have bodyFresh := sourceAllocation_originalFresh oldFrame allocate
    have first := sourceLnfSetCopyRun_protect (sourceLnfOverlayMemory_allocate memory allocate)
      (existingObjects_trans oldFrame (allocateOwned_existingObjects allocate)) copy
    exact sourceLnfCollapseLoopRun_protect first.2.1 bodyFresh first.2.2 first.1 loop
  | accepted read validate allocate copy loop publish =>
    have bodyFresh := sourceAllocation_originalFresh oldFrame allocate
    have first := sourceLnfSetCopyRun_protect (sourceLnfOverlayMemory_allocate memory allocate)
      (existingObjects_trans oldFrame (allocateOwned_existingObjects allocate)) copy
    have second := sourceLnfCollapseLoopRun_protect first.2.1 bodyFresh first.2.2 first.1 loop
    exact sourceLnfCollapsePublishRun_protect second.2 second.1 publish

theorem sourceMakeOverlay_collapse_originalFields {before made after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {head : Int} {seeds : Nat} {result : Option Nat}
    (live : StorageLive before) (make : SourceMakeLnfOverlayRun capture.overlay before made)
    (call : SourceLnfCollapseRun capture head seeds made after result) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after capture.overlay :=
  sourceLnfCollapseRun_protect (sourceMakeLnfOverlay_memory live make) (sourceMakeLnfOverlay_existingFrame make) call

theorem sourceLnfClearPrefix_collapse_originalFields {before cleared after : OwnedHeap}
    {capture : SourceLnfClosureCapture} {types moved affected seeds : Nat} {head : Int} {result : Option Nat}
    (live : StorageLive before)
    (prefixRun : SourceLnfRehangClearPrefixRun capture.overlay types moved affected before cleared)
    (call : SourceLnfCollapseRun capture head seeds cleared after result) :
    ExistingObjectFrame before.heap after.heap ∧ SourceLnfOverlayMemory before.heap after capture.overlay := by
  have first := sourceLnfRehangClearPrefix_originalFields live prefixRun
  exact sourceLnfCollapseRun_protect first.2.1 first.1 call

end LNF.Reducible.DfsD3

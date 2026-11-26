module

public import LNF.Reducible.SourceDeletionTreeSetFrames

public section

/-! Every actual local deletion phase frames vc except its literal native
    removal. Entry visited insertion uses an ordinary BEFORE separation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionEnterClock_vcSubset {before after : OwnedHeap} {intervals reverse ci vc visited : Nat}
    {node time nextTime : Int} (different : vc ≠ visited)
    (run : SourceDeletionEnterClockRun intervals reverse ci vc visited node time before nextTime after) :
    DeletionVcSubset before.heap after.heap vc := by
  cases run with
  | enter visit guardRead clock =>
    intro values typed
    have first := visitedInsert_otherSetFrame different visit
    have second := optionalTimestamp_setFrame clock
    exact ⟨values,(second vc values (first.trans typed)).trans (first.trans typed),fun _ member => member⟩

theorem sourceDeletionIteratorCreate_setFrame {before after : OwnedHeap} {tree graph reverse vc : Nat}
    {node : Int} {candidates : Bool} {cursor : Value}
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) :
    SetObjectFrame before.heap after.heap := by
  cases run with
  | native source typed allocate => exact allocateOwned_setObjectFrame allocate
  | reverseKeys source typed allocate => exact allocateOwned_setObjectFrame allocate

theorem sourceDeletionNext_setFrame {before after : Heap} {intervals reverse : Nat} {cursor : Value} {next : Option Int}
    (run : SourceDeletionNextRun intervals reverse cursor before next after) : SetObjectFrame before after := by
  cases run with
  | native mode nextRead =>
    cases nextRead with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance => exact arrayMutation_setObjectFrame (arraySet_mutation advance)
    | nativeDone => exact fun _ _ _ => rfl
    | sortedYield mode yieldRead => cases mode
    | sortedDone mode receiver typed exhausted => cases mode
  | reverseKeys mode source indexRead nonnegative typed scan advance => exact arrayMutation_setObjectFrame (arraySet_mutation advance)

theorem sourceDeletionEnteredTail_vcSubset {before after : OwnedHeap} {tree graph reverse vc : Nat}
    {node : Int} {mode : Bool} {cursor : Value}
    (run : SourceDeletionEnteredTailRun mode tree graph reverse vc node before cursor after) :
    DeletionVcSubset before.heap after.heap vc := by
  cases run with
  | tree falseMode iterator => exact deletionVcSubset_ofFrame (sourceDeletionIteratorCreate_setFrame iterator)
  | graph trueMode remove field capture clear iterator =>
    exact deletionVcSubset_trans (sourceNativeGraphSetRun_vcSubset (by decide) remove)
      (deletionVcSubset_ofFrame (setObjectFrame_trans (sourceDeletionClear_setFrame clear) (sourceDeletionIteratorCreate_setFrame iterator)))

theorem sourceDeletionEntry_vcSubset {before after : OwnedHeap} {tree intervals reverse graph ci vc visited frame : Nat}
    {node time nextTime : Int} (different : vc ≠ visited)
    (run : SourceDeletionEntryRun tree intervals reverse graph ci vc visited frame node time before nextTime after) :
    DeletionVcSubset before.heap after.heap vc := by
  cases run with
  | ready => exact deletionVcSubset_ofFrame (fun _ _ _ => rfl)
  | enter read clock membership storeMode tail storeIterator =>
    exact deletionVcSubset_trans (sourceDeletionEnterClock_vcSubset different clock)
      (deletionVcSubset_trans (deletionVcSubset_ofFrame (stringKeyWrite_setFrame storeMode))
        (deletionVcSubset_trans (sourceDeletionEnteredTail_vcSubset tail) (deletionVcSubset_ofFrame (stringKeyWrite_setFrame storeIterator))))

theorem sourceDeletionPending_setFrame {before after : OwnedHeap} {tree children intervals reverse pred vc ci frame : Nat}
    {source target time : Int}
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) :
    SetObjectFrame before.heap after.heap := by
  cases run with
  | none => exact fun _ _ _ => rfl
  | different read clear triggerRead unequal => exact stringKeyWrite_setFrame clear
  | lastChild read clear triggerRead empty highWrite => exact setObjectFrame_trans (stringKeyWrite_setFrame clear) (arrayMutation_setObjectFrame (arraySet_mutation highWrite))
  | locate read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    exact setObjectFrame_trans (stringKeyWrite_setFrame clear) (setObjectFrame_trans (sourceLocateNextTrigger_setFrame selector)
      (setObjectFrame_trans (stringKeyWrite_setFrame storeTrigger) (stringKeyWrite_setFrame storeRoot)))

theorem sourceDeletionPush_setFrame {before after : OwnedHeap} {stack frame : Nat} {node : Int} {trigger root : Option Int}
    (run : SourceDeletionPushRun stack node trigger root before frame after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | push allocate append => exact setObjectFrame_trans (allocateOwned_setObjectFrame allocate) (arrayMutation_setObjectFrame (arrayAppend_mutation _ _ _ _ append))

theorem sourceDeletionInitialStack_setFrame {before after : OwnedHeap} {stack frame : Nat} {node : Int} {trigger root : Option Int}
    (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : SetObjectFrame before.heap after.heap := by
  cases run with
  | start allocateFrame allocateStack => exact setObjectFrame_trans (allocateOwned_setObjectFrame allocateFrame) (allocateOwned_setObjectFrame allocateStack)

theorem sourceDeletionCandidate_setFrame {before after : OwnedHeap} {tree intervals reverse graph ci vc visited stack frame : Nat}
    {node child : Int} {newFrame : Option Nat}
    (run : SourceDeletionCandidateRun tree intervals reverse graph ci vc visited stack frame node child before newFrame after) :
    SetObjectFrame before.heap after.heap := by
  cases run with
  | graphAbsent => exact fun _ _ _ => rfl
  | graphVisited => exact fun _ _ _ => rfl
  | treeSkip => exact fun _ _ _ => rfl
  | graphPush mode member visitedRead parentField parentRead remove add storePending triggerRead rootRead push =>
    exact setObjectFrame_trans (sourceTreeRemoveEdge_setFrame remove) (setObjectFrame_trans (sourceTreeAddEdge_setFrame add)
      (setObjectFrame_trans (stringKeyWrite_setFrame storePending) (sourceDeletionPush_setFrame push)))
  | treePush mode included storePending triggerRead rootRead push => exact setObjectFrame_trans (stringKeyWrite_setFrame storePending) (sourceDeletionPush_setFrame push)

theorem sourceDeletionFinish_setFrame {before after : OwnedHeap} {intervals reverse ci stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) :
    SetObjectFrame before.heap after.heap := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    exact setObjectFrame_trans (sourceDeletionExitClock_setFrame clock) (arrayMutation_setObjectFrame (rebuildArrayPop_mutation pop))
  | parent clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    exact setObjectFrame_trans (sourceDeletionExitClock_setFrame clock)
      (setObjectFrame_trans (arrayMutation_setObjectFrame (rebuildArrayPop_mutation pop))
        (setObjectFrame_trans (stringKeyWrite_setFrame storeTrigger)
          (setObjectFrame_trans (stringKeyWrite_setFrame storeRoot) (stringKeyWrite_setFrame storeChild))))

end LNF.Reducible.DfsD3

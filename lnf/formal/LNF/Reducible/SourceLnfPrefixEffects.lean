module

public import LNF.Reducible.SourceLnfEffectHistory

public section

/-! Actual initializer/affected/lift/clearing operations embed chronologically,
    rather than taking a current owner/history certificate from their outputs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfMake_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    (run : SourceMakeLnfOverlayRun layout before after) : SourceLnfEffectHistory before after := by
  cases run with
  | make heads committed tuple => exact .allocate heads (.allocate committed (.allocate tuple (.done _)))

theorem sourceLnfLift_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {affected : Nat} {node : Int}
    (run : SourceLnfLiftRun layout affected node before after) : SourceLnfEffectHistory before after := by
  cases run with
  | unchanged => exact .done _
  | changed get walk different write singleton tuple append =>
    exact .dictionary write (.allocate singleton (.allocate tuple (.array (arrayAppend_mutation _ _ _ _ append) (.done _))))

theorem sourceLnfLiftList_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {affected : Nat} {nodes : List Int}
    (run : SourceLnfLiftListRun layout affected nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step lift tail ih => exact sourceLnfEffectHistory_trans (sourceLnfLift_effectHistory lift) ih

theorem sourceLnfHeaderClear_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {moved affected : Nat} {keys : List Int} (run : SourceLnfHeaderClearRun layout moved affected keys before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | skip guard tail ih => exact ih
  | lift guard call tail ih => exact sourceLnfEffectHistory_trans (sourceLnfLift_effectHistory call) ih

theorem sourceLnfClear_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {moved affected : Nat}
    (run : SourceLnfClearRun layout moved affected before after) : SourceLnfEffectHistory before after := by
  cases run with
  | affectedEmpty movedRead movedLifts empty => exact sourceLnfLiftList_effectHistory movedLifts
  | headerScan movedRead movedLifts sizeRead positive headerRead headers =>
    exact sourceLnfEffectHistory_trans (sourceLnfLiftList_effectHistory movedLifts) (sourceLnfHeaderClear_effectHistory headers)

theorem sourceLnfAffectedMaybeAdd_effectHistory {before after : OwnedHeap} {affected : Nat} {header : Int}
    (run : SourceLnfAffectedMaybeAdd affected header before after) : SourceLnfEffectHistory before after := by
  cases run with
  | zero => exact .done _
  | add guard call => exact sourceLnfNativeSet_effectHistory call

theorem sourceLnfAffectedWalk_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {affected : Nat} {node header : Int} (run : SourceLnfAffectedHeaderWalk layout affected node header before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step guard read add tail ih => exact sourceLnfEffectHistory_trans (sourceLnfAffectedMaybeAdd_effectHistory add) ih

theorem sourceLnfAffectedType_effectHistory {before after : OwnedHeap} {types affected : Nat} {node : Int}
    (run : SourceLnfAffectedTypeRun types affected node before after) : SourceLnfEffectHistory before after := by
  cases run with
  | reducible read add => exact sourceLnfNativeSet_effectHistory add
  | other => exact .done _

theorem sourceLnfAffectedNode_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types affected : Nat} {node : Int} (run : SourceLnfAffectedNodeRun layout types affected node before after) : SourceLnfEffectHistory before after := by
  cases run with
  | node typeRun get add walk =>
    exact sourceLnfEffectHistory_trans (sourceLnfAffectedType_effectHistory typeRun)
      (sourceLnfEffectHistory_trans (sourceLnfAffectedMaybeAdd_effectHistory add) (sourceLnfAffectedWalk_effectHistory walk))

theorem sourceLnfAffectedList_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout}
    {types affected : Nat} {nodes : List Int} (run : SourceLnfAffectedListRun layout types affected nodes before after) : SourceLnfEffectHistory before after := by
  induction run with
  | done => exact .done _
  | step call tail ih => exact sourceLnfEffectHistory_trans (sourceLnfAffectedNode_effectHistory call) ih

theorem sourceLnfAffected_effectHistory {before after : OwnedHeap} {layout : SourceLnfOverlayLayout} {types moved affected : Nat}
    (run : SourceLnfAffectedRun layout types moved affected before after) : SourceLnfEffectHistory before after := by
  cases run with
  | collect allocate enumerate loop => exact .allocate allocate (sourceLnfAffectedList_effectHistory loop)

end LNF.Reducible.DfsD3

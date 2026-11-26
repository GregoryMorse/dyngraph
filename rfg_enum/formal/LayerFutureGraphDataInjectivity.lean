module
public import LayerCompletedHistoryRanks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_completed_history_plan_data_ext (first second : LayerCompletedHistory C F)
    (samePlan : first.plan = second.plan)
    (sameData : layerCompletedHistoryData first = layerCompletedHistoryData second) : first = second := by
  rcases first with ⟨plan, history, placed⟩
  rcases second with ⟨otherPlan, otherHistory, otherPlaced⟩
  dsimp only at samePlan
  subst otherPlan
  have histories : history = otherHistory := by
    apply Subtype.ext
    funext target
    apply Subtype.ext
    apply layer_incoming_bits_ext
    · apply Bool.eq_iff_iff.mpr
      have direct := congrArg (fun data : LevelAssemblyData C F => data.direct target.val) sameData
      change ((history.val target).val.direct = true) = ((otherHistory.val target).val.direct = true) at direct
      exact Iff.of_eq direct
    · funext f
      exact congrArg (fun data : LevelAssemblyData C F => data.freeEdges f target.val) sameData
  subst otherHistory
  rfl

/-- In an empty-seed future, graph data also fixes the complete plan:
longest-path ranks fix positions, and occupied final rank fixes length. -/
theorem layer_future_same_graph_data_history (cones : FiniteListing C) (frees : FiniteListing F)
    (firstLayers secondLayers : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (emptyDepth : plan.depth = 0)
    (first : LayerFuturePath plan firstLayers) (second : LayerFuturePath plan secondLayers)
    (sameData : layerCompletedHistoryData (layerFutureCompleteHistory firstLayers plan history first) =
      layerCompletedHistoryData (layerFutureCompleteHistory secondLayers plan history second)) :
    layerFutureCompleteHistory firstLayers plan history first =
      layerFutureCompleteHistory secondLayers plan history second := by
  have positions := layer_completed_history_same_data_positions cones frees
    (layerFutureCompleteHistory firstLayers plan history first)
    (layerFutureCompleteHistory secondLayers plan history second) sameData
  have heights :
      layerPrefixActualHeight cones frees (layerFutureCompleteHistory firstLayers plan history first).plan =
      layerPrefixActualHeight cones frees (layerFutureCompleteHistory secondLayers plan history second).plan := by
    unfold layerPrefixActualHeight
    rw [positions]
  rw [layer_future_empty_seed_actual_height cones frees firstLayers plan history emptyDepth first,
    layer_future_empty_seed_actual_height cones frees secondLayers plan history emptyDepth second] at heights
  apply layer_completed_history_plan_data_ext _ _ ?_ sameData
  apply layer_prefix_plan_ext
  · exact congrArg LevelAssemblyData.focus sameData
  · exact positions
  · rw [layer_future_completed_depth, layer_future_completed_depth, heights]
  · exact (layer_future_completed_return firstLayers plan history first).trans
      (layer_future_completed_return secondLayers plan history second).symm

noncomputable def layerBoundedFutureGraphData (bound : Nat) (plan : LayerPrefixPlan C F)
    (history : LayerGoodPrefixConfiguration plan) (path : LayerBoundedFuturePath plan bound) :
    LevelAssemblyData C F :=
  layerCompletedHistoryData (layerBoundedFutureCompleteHistory bound plan history path)

theorem layer_bounded_future_graph_data_injective (cones : FiniteListing C) (frees : FiniteListing F)
    (bound : Nat) (plan : LayerPrefixPlan C F) (history : LayerGoodPrefixConfiguration plan)
    (emptyDepth : plan.depth = 0) : Function.Injective (layerBoundedFutureGraphData bound plan history) := by
  intro first second same
  apply layer_bounded_future_complete_history_injective bound plan history
  exact layer_future_same_graph_data_history cones frees first.fst.val second.fst.val plan history emptyDepth
    first.snd second.snd same

end ReducibleFlow.Formal


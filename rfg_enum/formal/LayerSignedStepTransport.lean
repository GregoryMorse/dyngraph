module
public import LayerFutureSignedRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

/-- Signed next-step weights transport through the actual accepted
configuration bijection. No assumption of regime-termwise invariance
or of a compressed continuation is used. -/
theorem layer_plain_signed_step_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerPlainValuesMatch firstFrees secondFrees labels firstValue secondValue)
    (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones firstFrees layers first selected firstValue key =
      layerFuturePlainSignedStep cones secondFrees layers second
        ((layerNextSelectionLabels labels first second same).forward selected) secondValue key := by
  rw [layer_future_plain_signed_step_good, layer_future_plain_signed_step_good]
  apply weighted_sum_relabel_integer _ _ (layerSelectionConfigurationLabels labels first second same selected)
  intro config
  exact layer_plain_future_table_transport cones firstFrees secondFrees labels layers _ _
    (layer_selection_successor_match labels first second same selected) _ _
    (layer_plain_tracked_next_transport cones firstFrees secondFrees labels first second same
      selected config firstValue secondValue values) key

theorem layer_refined_signed_step_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second) (selected : LayerNextSelection first)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones firstFrees layers first selected firstValue key histogram =
      layerFutureRefinedSignedStep cones secondFrees layers second
        ((layerNextSelectionLabels labels first second same).forward selected) secondValue key histogram := by
  rw [layer_future_refined_signed_step_good, layer_future_refined_signed_step_good]
  apply weighted_sum_relabel_integer _ _ (layerSelectionConfigurationLabels labels first second same selected)
  intro config
  exact layer_future_refined_table_transport cones firstFrees secondFrees labels layers _ _
    (layer_selection_successor_match labels first second same selected) _ _
    (layer_tracked_next_transport cones firstFrees secondFrees labels first second same
      selected config firstValue secondValue values) key histogram

end ReducibleFlow.Formal


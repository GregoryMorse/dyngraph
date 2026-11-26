module
public import LayerRawCounterTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F G : Type w}

open Classical

/-- The full contribution of one signed regime assignment, with the
actual continuation evaluated after every eligible incoming configuration. -/
noncomputable def layerPlainRegimeBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun config =>
        layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected config.val old) key)).sum

noncomputable def layerRefinedRegimeBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
    ((layerRegimeConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun config =>
        layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
          (layerRawTrackedNext cones frees plan selected config.val old) key histogram)).sum

theorem layer_plain_regime_branch_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : LayerNextSelection first) (secondSelected : LayerNextSelection second)
    (marks : ∀ node, secondSelected.val ((layerFreeNodeLabels labels).forward node) ↔ firstSelected.val node)
    (firstRegimes : {node : Sum C F // firstSelected.val node} → LayerIncomingRegime)
    (secondRegimes : {node : Sum C G // secondSelected.val node} → LayerIncomingRegime)
    (regimes : ∀ target, secondRegimes
      ((layerSelectedFreeLabels labels firstSelected.val secondSelected.val marks).forward target) = firstRegimes target)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue) (key : Nat × Nat × Bool) :
    layerPlainRegimeBranch cones firstFrees layers first firstSelected firstRegimes firstValue key =
      layerPlainRegimeBranch cones secondFrees layers second secondSelected secondRegimes secondValue key := by
  unfold layerPlainRegimeBranch
  rw [layer_raw_regime_sign_transport cones firstFrees secondFrees labels firstSelected.val secondSelected.val
    marks firstRegimes secondRegimes regimes]
  apply congrArg (fun count => layerRegimeAssignmentSign
    (layerNextTargetListing cones secondFrees secondSelected.val) secondRegimes * count)
  apply weighted_sum_relabel_integer _ _
    (layerRawRegimeConfigurationLabels labels first second same firstSelected.val secondSelected.val
      marks firstRegimes secondRegimes regimes)
  intro config
  exact layer_plain_future_table_transport cones firstFrees secondFrees labels layers _ _
    (layer_cohort_state_next labels first second same firstSelected.val secondSelected.val marks
      firstSelected.property.1 secondSelected.property.1 firstSelected.property.2.1 secondSelected.property.2.1) _ _
    (layer_tracked_match_implies_plain firstFrees secondFrees labels _ _
      (layer_raw_tracked_next_transport cones firstFrees secondFrees labels first second same
        firstSelected secondSelected marks config.val firstValue secondValue values)) key

theorem layer_refined_regime_branch_transport (cones : FiniteListing C)
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G) (labels : LabelIso F G)
    (layers : Nat) (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (same : LayerCohortStateMatch labels first second)
    (firstSelected : LayerNextSelection first) (secondSelected : LayerNextSelection second)
    (marks : ∀ node, secondSelected.val ((layerFreeNodeLabels labels).forward node) ↔ firstSelected.val node)
    (firstRegimes : {node : Sum C F // firstSelected.val node} → LayerIncomingRegime)
    (secondRegimes : {node : Sum C G // secondSelected.val node} → LayerIncomingRegime)
    (regimes : ∀ target, secondRegimes
      ((layerSelectedFreeLabels labels firstSelected.val secondSelected.val marks).forward target) = firstRegimes target)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (values : LayerTrackedValuesMatch labels firstValue secondValue)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRegimeBranch cones firstFrees layers first firstSelected firstRegimes firstValue key histogram =
      layerRefinedRegimeBranch cones secondFrees layers second secondSelected secondRegimes secondValue key histogram := by
  unfold layerRefinedRegimeBranch
  rw [layer_raw_regime_sign_transport cones firstFrees secondFrees labels firstSelected.val secondSelected.val
    marks firstRegimes secondRegimes regimes]
  apply congrArg (fun count => layerRegimeAssignmentSign
    (layerNextTargetListing cones secondFrees secondSelected.val) secondRegimes * count)
  apply weighted_sum_relabel_integer _ _
    (layerRawRegimeConfigurationLabels labels first second same firstSelected.val secondSelected.val
      marks firstRegimes secondRegimes regimes)
  intro config
  exact layer_future_refined_table_transport cones firstFrees secondFrees labels layers _ _
    (layer_cohort_state_next labels first second same firstSelected.val secondSelected.val marks
      firstSelected.property.1 secondSelected.property.1 firstSelected.property.2.1 secondSelected.property.2.1) _ _
    (layer_raw_tracked_next_transport cones firstFrees secondFrees labels first second same
      firstSelected secondSelected marks config.val firstValue secondValue values) key histogram

end ReducibleFlow.Formal



module
public import LayerNextRegimeSplit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The actual full signed step is the sum over all enabled regimes.
The source-row representation and column representation agree with the
same complete continuation weight. -/
theorem layer_plain_signed_step_enabled_branches (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
          layerPlainRegimeBranch cones frees layers plan selected regimes.val old key)).sum := by
  have sieve := layer_enabled_regime_weighted_sieve
    (layerNextTargetListing cones frees selected.val) frees (LayerNextProfiles plan selected.val)
    (fun config => layerFuturePlainTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config old) key)
  exact (layer_future_plain_signed_step_good cones frees layers plan selected old key).trans sieve.symm

theorem layer_refined_signed_step_enabled_branches (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected old key histogram =
      ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
          layerRefinedRegimeBranch cones frees layers plan selected regimes.val old key histogram)).sum := by
  have sieve := layer_enabled_regime_weighted_sieve
    (layerNextTargetListing cones frees selected.val) frees (LayerNextProfiles plan selected.val)
    (fun config => layerFutureRefinedTable cones frees layers (layerSelectionSuccessor plan selected)
      (layerRawTrackedNext cones frees plan selected config old) key histogram)
  exact (layer_future_refined_signed_step_good cones frees layers plan selected old key histogram).trans sieve.symm

/-- Full noninitial-step histogram formula, including every enabled
cone and virtual-return regime and its actual signed future weight. -/
theorem layer_plain_signed_step_fresh_populations (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
        ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
          (productListing boolListing boolListing)).elements.map (fun counts =>
            (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
              (productListing boolListing boolListing) counts : Int) *
            layerFreshPlainPopulationBranch cones frees layers plan selected
              (layerNonFreshBase plan selected fixed) old key counts)).sum)).sum := by
  rw [layer_plain_signed_step_enabled_branches]
  have product := layer_next_enabled_regime_product_sum cones frees plan selected later
    (fun regimes => layerPlainRegimeBranch cones frees layers plan selected regimes old key)
  refine product.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro fixed _
  exact layer_fresh_plain_regime_population_successor cones frees layers plan selected
    (layerNonFreshBase plan selected fixed) old idle key

theorem layer_refined_signed_step_fresh_populations (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected old key histogram =
      ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
        ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
          (productListing boolListing boolListing)).elements.map (fun counts =>
            (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
              (productListing boolListing boolListing) counts : Int) *
            layerFreshRefinedPopulationBranch cones frees layers plan selected
              (layerNonFreshBase plan selected fixed) old key histogram counts)).sum)).sum := by
  rw [layer_refined_signed_step_enabled_branches]
  have product := layer_next_enabled_regime_product_sum cones frees plan selected later
    (fun regimes => layerRefinedRegimeBranch cones frees layers plan selected regimes old key histogram)
  refine product.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro fixed _
  exact layer_fresh_refined_regime_population_successor cones frees layers plan selected
    (layerNonFreshBase plan selected fixed) old idle key histogram

noncomputable def layerPlainRegimeHistogramStep (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) : Int :=
  if plan.depth ≠ 0 then
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerFreshPlainPopulationBranch cones frees layers plan selected
            (layerNonFreshBase plan selected fixed) old key counts)).sum)).sum
  else
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerPlainRegimeBranch cones frees layers plan selected regimes.val old key)).sum

noncomputable def layerRefinedRegimeHistogramStep (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) : Int :=
  if plan.depth ≠ 0 then
    ((layerNonFreshEnabledAssignmentListing cones frees plan selected).elements.map (fun fixed =>
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerFreshRefinedPopulationBranch cones frees layers plan selected
            (layerNonFreshBase plan selected fixed) old key histogram counts)).sum)).sum
  else
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRefinedRegimeBranch cones frees layers plan selected regimes.val old key histogram)).sum

theorem layer_plain_regime_histogram_step_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerPlainRegimeHistogramStep cones frees layers plan selected old key =
      layerFuturePlainSignedStep cones frees layers plan selected old key := by
  unfold layerPlainRegimeHistogramStep
  by_cases later : plan.depth ≠ 0
  · rw [if_pos later]
    exact (layer_plain_signed_step_fresh_populations cones frees layers plan selected later old idle key).symm
  · rw [if_neg later]
    exact (layer_plain_signed_step_enabled_branches cones frees layers plan selected old key).symm

theorem layer_refined_regime_histogram_step_exact (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerRefinedRegimeHistogramStep cones frees layers plan selected old key histogram =
      layerFutureRefinedSignedStep cones frees layers plan selected old key histogram := by
  unfold layerRefinedRegimeHistogramStep
  by_cases later : plan.depth ≠ 0
  · rw [if_pos later]
    exact (layer_refined_signed_step_fresh_populations cones frees layers plan selected later old idle key histogram).symm
  · rw [if_neg later]
    exact (layer_refined_signed_step_enabled_branches cones frees layers plan selected old key histogram).symm

end ReducibleFlow.Formal



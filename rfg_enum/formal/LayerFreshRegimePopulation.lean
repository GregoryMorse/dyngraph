module
public import LayerFreshRegimeBranches
public import IntegerHistogramGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Mathematical descent of the actual signed branch to its four fresh
populations. This is not an asserted executable representative selection. -/
noncomputable def layerFreshPlainPopulationBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (counts : ColorPopulationVector (layerRegimeFreshListing frees plan selected) (Bool × Bool)) : Int :=
  fiberConstantIntegerValue (colorPopulationVector (layerRegimeFreshListing frees plan selected))
    (fun codes => layerPlainRegimeBranch cones frees layers plan selected
      (layerFreshRegimes plan selected base codes) old key) counts

noncomputable def layerFreshRefinedPopulationBranch (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (counts : ColorPopulationVector (layerRegimeFreshListing frees plan selected) (Bool × Bool)) : Int :=
  fiberConstantIntegerValue (colorPopulationVector (layerRegimeFreshListing frees plan selected))
    (fun codes => layerRefinedRegimeBranch cones frees layers plan selected
      (layerFreshRegimes plan selected base codes) old key histogram) counts

theorem layer_fresh_plain_population_branch_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerFreshPlainPopulationBranch cones frees layers plan selected base old key
      (colorPopulationVector (layerRegimeFreshListing frees plan selected) codes) =
      layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key :=
  fiber_constant_integer_value_at _ _
    (fun first second same => layer_fresh_plain_regime_branch_constant cones frees layers plan selected base
      first second same old idle key) codes

theorem layer_fresh_refined_population_branch_realization (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (codes : LayerRegimeFreshVertex plan selected → Bool × Bool) :
    layerFreshRefinedPopulationBranch cones frees layers plan selected base old key histogram
      (colorPopulationVector (layerRegimeFreshListing frees plan selected) codes) =
      layerRefinedRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key histogram :=
  fiber_constant_integer_value_at _ _
    (fun first second same => layer_fresh_refined_regime_branch_constant cones frees layers plan selected base
      first second same old idle key histogram) codes

/-- Exact four-class multinomial aggregation of full plain continuations,
with every cone/virtual-return regime held fixed. Empty fresh classes
and impossible count vectors are handled by the proved coefficient. -/
theorem layer_fresh_plain_regime_population_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    ((generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements.map (fun codes =>
        layerPlainRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key)).sum =
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerFreshPlainPopulationBranch cones frees layers plan selected base old key counts)).sum := by
  have replaced := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements)
    (fun codes _ => (layer_fresh_plain_population_branch_realization cones frees layers plan selected base old idle key codes).symm))
  exact replaced.trans (color_population_vector_weighted_grouping (layerRegimeFreshListing frees plan selected)
    (productListing boolListing boolListing) (layerFreshPlainPopulationBranch cones frees layers plan selected base old key))

theorem layer_fresh_refined_regime_population_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (base : {node : Sum C F // selected.val node} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    ((generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements.map (fun codes =>
        layerRefinedRegimeBranch cones frees layers plan selected (layerFreshRegimes plan selected base codes) old key histogram)).sum =
      ((colorPopulationVectorListing (layerRegimeFreshListing frees plan selected)
        (productListing boolListing boolListing)).elements.map (fun counts =>
          (colorPopulationVectorCoefficient (layerRegimeFreshListing frees plan selected)
            (productListing boolListing boolListing) counts : Int) *
          layerFreshRefinedPopulationBranch cones frees layers plan selected base old key histogram counts)).sum := by
  have replaced := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing (layerRegimeFreshListing frees plan selected)
      (fun _ => productListing boolListing boolListing)).elements)
    (fun codes _ => (layer_fresh_refined_population_branch_realization cones frees layers plan selected base old idle key histogram codes).symm))
  exact replaced.trans (color_population_vector_weighted_grouping (layerRegimeFreshListing frees plan selected)
    (productListing boolListing boolListing) (layerFreshRefinedPopulationBranch cones frees layers plan selected base old key histogram))

end ReducibleFlow.Formal



module
public import LayerRegimeProductSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

def LayerRegimeAssignmentEnabled (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v)

noncomputable def layerEnabledRegimeAssignmentListing (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) :
    FiniteListing {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} :=
  subtypeListing (layerRegimeAssignmentListing vertices) (LayerRegimeAssignmentEnabled profiles)

theorem layer_disabled_regime_weighted_sum (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (disabled : ¬ LayerRegimeAssignmentEnabled profiles regimes)
    (weight : LayerIncomingConfiguration profiles → Int) :
    ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
      (fun config => weight config.val)).sum = 0 := by
  have absent : (layerRegimeConfigurationListing vertices frees profiles regimes).elements = [] := by
    cases shape : (layerRegimeConfigurationListing vertices frees profiles regimes).elements with
    | nil => rfl
    | cons config rest => exact False.elim (disabled (fun v => (config.property v).1))
  rw [absent]
  rfl

/-- Only regimes enabled by the transition are summed. Disabled tuples
are empty configuration families, rather than extra counted objects. -/
theorem layer_enabled_regime_weighted_sieve (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) :
    ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes.val *
        ((layerRegimeConfigurationListing vertices frees profiles regimes.val).elements.map
          (fun config => weight config.val)).sum)).sum =
      ((layerGoodConfigurationListing vertices frees profiles).elements.map
        (fun config => weight config.val)).sum := by
  rw [layerEnabledRegimeAssignmentListing]
  refine (weighted_subtype_sum_integer (layerRegimeAssignmentListing vertices)
    (LayerRegimeAssignmentEnabled profiles) (fun regimes => layerRegimeAssignmentSign vertices regimes *
      ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
        (fun config => weight config.val)).sum)).trans ?_
  refine Eq.trans ?_ (layer_regime_weighted_configuration_sieve vertices frees profiles weight)
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  by_cases enabled : LayerRegimeAssignmentEnabled profiles regimes
  · rw [if_pos enabled]
  · rw [if_neg enabled, layer_disabled_regime_weighted_sum vertices frees profiles regimes enabled weight,
      Int.mul_zero]

theorem layer_enabled_regime_configuration_count (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) :
    ((layerEnabledRegimeAssignmentListing vertices profiles).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes.val *
        (finiteCardinality ⟨layerRegimeConfigurationListing vertices frees profiles regimes.val⟩ : Int))).sum =
      (finiteCardinality ⟨layerGoodConfigurationListing vertices frees profiles⟩ : Int) := by
  have exactCount := layer_enabled_regime_weighted_sieve vertices frees profiles (fun _ => 1)
  have constants : ∀ regimes,
      ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
        (fun config => (1 : Int))).sum =
        (finiteCardinality ⟨layerRegimeConfigurationListing vertices frees profiles regimes⟩ : Int) := by
    intro regimes
    simpa only [Int.one_mul] using
      finite_listing_constant_integer (layerRegimeConfigurationListing vertices frees profiles regimes) 1
  have goodConstant := finite_listing_constant_integer (layerGoodConfigurationListing vertices frees profiles) (1 : Int)
  simp only [Int.one_mul] at goodConstant
  rw [goodConstant] at exactCount
  refine Eq.trans ?_ exactCount
  apply congrArg List.sum
  apply List.map_congr_left
  intro regimes _
  rw [constants]

end ReducibleFlow.Formal


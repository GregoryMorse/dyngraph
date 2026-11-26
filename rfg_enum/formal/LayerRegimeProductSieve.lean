module
public import LayerIncomingRegimes
public import BipartiteDegreeColumns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {C : Type u} {F : Type w} {V : Type q}

open Classical

noncomputable def layerIncomingBitsListing (frees : FiniteListing F) : FiniteListing (LayerIncomingBits F) := by
  let records := productListing boolListing (predicateListing frees.elements frees.complete)
  exact listingFromCover (records.elements.map (fun record => LayerIncomingBits.mk record.1 record.2))
    (fun bits => List.mem_map.mpr ⟨(bits.direct, bits.freeSources), records.complete _, by cases bits; rfl⟩)

abbrev LayerEligibleColumn (profile : LayerIncomingProfile C F) :=
  {bits : LayerIncomingBits F // LayerColumnEligible profile bits}

noncomputable def layerEligibleColumnListing (frees : FiniteListing F) (profile : LayerIncomingProfile C F) :
    FiniteListing (LayerEligibleColumn profile) :=
  subtypeListing (layerIncomingBitsListing frees) (LayerColumnEligible profile)

abbrev LayerIncomingConfiguration (profiles : V → LayerIncomingProfile C F) :=
  ∀ v, LayerEligibleColumn (profiles v)

noncomputable def layerIncomingConfigurationListing (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) : FiniteListing (LayerIncomingConfiguration profiles) :=
  generalPiListing vertices (fun v => layerEligibleColumnListing frees (profiles v))

def LayerConfigurationGood (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) : Prop := ∀ v, LayerColumnGood (profiles v) (config v).val

noncomputable def layerGoodConfigurationListing (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) :
    FiniteListing {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} :=
  subtypeListing (layerIncomingConfigurationListing vertices frees profiles) (LayerConfigurationGood profiles)

noncomputable def layerRegimeAssignmentListing (vertices : FiniteListing V) :
    FiniteListing (V → LayerIncomingRegime) := generalPiListing vertices (fun _ => layerIncomingRegimeListing)

def LayerRegimeConfigurationCompatible (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (config : LayerIncomingConfiguration profiles) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v) ∧
    LayerIncomingRegimeMatches (profiles v) (config v).val (regimes v)

noncomputable def layerRegimeConfigurationListing (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    FiniteListing {config : LayerIncomingConfiguration profiles //
      LayerRegimeConfigurationCompatible profiles regimes config} :=
  subtypeListing (layerIncomingConfigurationListing vertices frees profiles)
    (LayerRegimeConfigurationCompatible profiles regimes)

def layerRegimeAssignmentSign (vertices : FiniteListing V) (regimes : V → LayerIncomingRegime) : Int :=
  (vertices.elements.map (fun v => layerIncomingRegimeSign (regimes v))).prod

theorem layer_indicator_product (vertices : FiniteListing V) (valid : V → Prop) [DecidablePred valid] :
    (vertices.elements.map (fun v => if valid v then (1 : Int) else 0)).prod =
      if ∀ v, valid v then 1 else 0 := by
  by_cases allValid : ∀ v, valid v
  · rw [if_pos allValid]
    have factors : (fun v => if valid v then (1 : Int) else 0) = fun _ => 1 := by
      funext v
      rw [if_pos (allValid v)]
    rw [factors]
    exact bipartite_integer_product_ones vertices.elements
  · rw [if_neg allValid]
    have missing : ∃ v, ¬ valid v := Classical.byContradiction (fun absent =>
      allValid (fun v => Classical.byContradiction (fun invalid => absent ⟨v, invalid⟩)))
    obtain ⟨v, invalid⟩ := missing
    exact list_product_zero_member_integer (List.mem_map.mpr ⟨v, vertices.complete v, if_neg invalid⟩)

theorem layer_signed_indicator_product (vertices : FiniteListing V) (valid : V → Prop)
    [DecidablePred valid] (sign : V → Int) :
    (vertices.elements.map (fun v => if valid v then sign v else 0)).prod =
      if ∀ v, valid v then (vertices.elements.map sign).prod else 0 := by
  by_cases allValid : ∀ v, valid v
  · rw [if_pos allValid]
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    exact if_pos (allValid v)
  · rw [if_neg allValid]
    have missing : ∃ v, ¬ valid v := Classical.byContradiction (fun absent =>
      allValid (fun v => Classical.byContradiction (fun invalid => absent ⟨v, invalid⟩)))
    obtain ⟨v, invalid⟩ := missing
    exact list_product_zero_member_integer (List.mem_map.mpr ⟨v, vertices.complete v, if_neg invalid⟩)

theorem layer_regime_compatibility_product (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (config : LayerIncomingConfiguration profiles)
    (regimes : V → LayerIncomingRegime) :
    (vertices.elements.map (fun v => layerIncomingRegimeWeight (profiles v) (config v).val (regimes v))).prod =
      if LayerRegimeConfigurationCompatible profiles regimes config
      then layerRegimeAssignmentSign vertices regimes else 0 := by
  let valid := fun v => LayerIncomingRegimeEnabled (profiles v) (regimes v) ∧
    LayerIncomingRegimeMatches (profiles v) (config v).val (regimes v)
  have each : ∀ v, layerIncomingRegimeWeight (profiles v) (config v).val (regimes v) =
      if valid v then layerIncomingRegimeSign (regimes v) else 0 := by
    intro v
    by_cases accepted : valid v <;> simp [layerIncomingRegimeWeight, valid] at accepted ⊢ <;> simp [accepted]
  have products := congrArg List.prod (List.map_congr_left (l := vertices.elements) (fun v _ => each v))
  refine products.trans ?_
  have signed := layer_signed_indicator_product vertices valid (fun v => layerIncomingRegimeSign (regimes v))
  by_cases accepted : LayerRegimeConfigurationCompatible profiles regimes config
  · have allValid : ∀ v, valid v := accepted
    rw [if_pos allValid] at signed
    rw [if_pos accepted]
    exact signed
  · have notAll : ¬ ∀ v, valid v := accepted
    rw [if_neg notAll] at signed
    rw [if_neg accepted]
    exact signed

theorem layer_regime_assignment_indicator (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) (config : LayerIncomingConfiguration profiles) :
    ((layerRegimeAssignmentListing vertices).elements.map (fun regimes =>
      if LayerRegimeConfigurationCompatible profiles regimes config
      then layerRegimeAssignmentSign vertices regimes else 0)).sum =
      if LayerConfigurationGood profiles config then (1 : Int) else 0 := by
  have factored := weighted_pi_sum_general_integer vertices (fun _ => layerIncomingRegimeListing)
    (fun v regime => layerIncomingRegimeWeight (profiles v) (config v).val regime)
  have products := congrArg List.sum (List.map_congr_left
    (l := (layerRegimeAssignmentListing vertices).elements) (fun regimes _ =>
    layer_regime_compatibility_product vertices profiles config regimes))
  change ((layerRegimeAssignmentListing vertices).elements.map (fun regimes =>
    (vertices.elements.map (fun v => layerIncomingRegimeWeight (profiles v) (config v).val (regimes v))).prod)).sum = _
      at factored
  rw [products] at factored
  refine factored.trans ?_
  have indicators := congrArg List.prod (List.map_congr_left (l := vertices.elements) (fun v _ =>
    layer_incoming_regime_indicator (profiles v) (config v).val))
  refine indicators.trans ?_
  exact layer_indicator_product vertices _

/-- Arbitrary configuration weights are preserved. In particular this
identity holds separately for every direct-set/return/degree key. -/
theorem layer_regime_weighted_configuration_sieve (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) :
    ((layerRegimeAssignmentListing vertices).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes *
        ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
          (fun config => weight config.val)).sum)).sum =
      ((layerGoodConfigurationListing vertices frees profiles).elements.map
        (fun config => weight config.val)).sum := by
  have terms : ∀ regimes,
      layerRegimeAssignmentSign vertices regimes *
        ((layerRegimeConfigurationListing vertices frees profiles regimes).elements.map
          (fun config => weight config.val)).sum =
      ((layerIncomingConfigurationListing vertices frees profiles).elements.map (fun config =>
        (if LayerRegimeConfigurationCompatible profiles regimes config
          then layerRegimeAssignmentSign vertices regimes else 0) * weight config)).sum := by
    intro regimes
    rw [layerRegimeConfigurationListing, weighted_subtype_sum_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro config _
    by_cases compatible : LayerRegimeConfigurationCompatible profiles regimes config <;> simp [compatible]
  have rewriteTerms := congrArg List.sum (List.map_congr_left
    (l := (layerRegimeAssignmentListing vertices).elements) (fun regimes _ => terms regimes))
  rw [rewriteTerms, sum_map_exchange_integer]
  rw [layerGoodConfigurationListing, weighted_subtype_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro config _
  rw [sum_map_mul_right_integer, layer_regime_assignment_indicator]
  by_cases good : LayerConfigurationGood profiles config <;> simp [good]

theorem layer_regime_configuration_count (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) :
    ((layerRegimeAssignmentListing vertices).elements.map (fun regimes =>
      layerRegimeAssignmentSign vertices regimes *
        (finiteCardinality ⟨layerRegimeConfigurationListing vertices frees profiles regimes⟩ : Int))).sum =
      (finiteCardinality ⟨layerGoodConfigurationListing vertices frees profiles⟩ : Int) := by
  have exactCount := layer_regime_weighted_configuration_sieve vertices frees profiles (fun _ => 1)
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


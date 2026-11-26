module
public import LayerRefinedProductionIncomingAggregation
public import LayerPlainFullCompositionStep
public import LayerPlainProductionIncomingTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The full signed incoming assignment sum uses only executable
correct-total fresh composition rows and numeric cone/return packets. -/
theorem layer_signed_summary_incoming_compositions (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (later : plan.depth ≠ 0) (continuation : LayerPlainRegimeSummary → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
          continuation (layerPlainRegimeSummary cones frees plan selected regimes.val))).sum =
    ((numericPopulationRowListing (layerRegimeFreshListing frees plan selected).elements.length
      layerOutgoingCellClasses).elements.map (fun row =>
        (numericSequentialMultinomial (layerRegimeFreshListing frees plan selected).elements.length
          (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
            layerOutgoingCellClasses row).val : Int) *
        layerNumericPacketTransition
          (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
          (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
          (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
          (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
          (fun code => (row.val code).val) continuation)).sum := by
  rw [layer_signed_summary_incoming_numeric_packets cones frees plan selected later continuation]
  let fresh := layerRegimeFreshListing frees plan selected
  let incoming := fun counts : NumericPopulationVector fresh.elements.length (Bool × Bool) =>
    layerNumericPacketTransition
      (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
      (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
      (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
      (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
      (fun code => (counts code).val) continuation
  have restricted := numeric_population_row_supported_sum fresh.elements.length layerOutgoingCellClasses
    (colorPopulationVectorListing fresh layerOutgoingCellClasses)
    (fun counts => (colorPopulationVectorCoefficient fresh layerOutgoingCellClasses counts : Int) * incoming counts) (by
      intro counts wrong
      rw [color_population_vector_coefficient_numeric,
        numeric_color_population_wrong_total _ _ _ wrong, Int.natCast_zero, Int.zero_mul])
  refine restricted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  rw [layer_plain_fresh_composition_coefficient]

/-- The numerical cone profile compiler is determined by the actual
represented previous-cone mask, without inspecting fresh source labels. -/
theorem layer_refined_production_prefix_cone_kind [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache) (target : C) :
    layerPlainProductionCacheConeKind cones plan.focus (layerRefinedProductionCachePlain cache) target =
      layerConePickerKind (layerNextIncomingProfile plan (.inl target)) := by
  have exactKind := layer_plain_cache_cone_kind_exact cones
    (layerPlainCountStateOfPlan frees plan value) target
  rw [← layer_refined_production_prefix_plain_cache frees plan value idle cache rep] at exactKind
  exact exactKind

theorem layer_refined_production_prefix_cone_kinds [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (selected : LayerNextSelection plan) (chosen : C → Bool)
    (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerSelectedConeProfileKinds cones plan selected =
      layerPlainProductionCacheConeKinds cones plan.focus (layerRefinedProductionCachePlain cache) chosen := by
  have kinds : layerSelectedConeProfileKinds cones plan selected =
      ((layerSelectedConePickerListing cones plan selected).elements.map
        (fun c => layerPlainProductionCacheConeKind cones plan.focus
          (layerRefinedProductionCachePlain cache) c.val)) := by
    apply List.map_congr_left
    intro c _
    exact (layer_refined_production_prefix_cone_kind cones frees plan value idle cache rep c.val).symm
  rw [kinds]
  have values := congrArg (fun entries : List C =>
    entries.map (layerPlainProductionCacheConeKind cones plan.focus (layerRefinedProductionCachePlain cache)))
      (subtype_listing_values cones (fun c => selected.val (.inl c)))
  rw [List.map_map] at values
  simp only [Function.comp_def] at values
  change ((subtypeListing cones (fun c => selected.val (.inl c))).elements.map
    (fun c => layerPlainProductionCacheConeKind cones plan.focus
      (layerRefinedProductionCachePlain cache) c.val)) = _
  rw [values]
  unfold layerPlainProductionCacheConeKinds
  congr 1
  apply congrArg (fun test : C → Bool => cones.elements.filter test)
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (selectionMatch c).symm

/-- Every incoming regime label is eliminated by the executable
cache-only incoming table, at any joint summary continuation. -/
theorem layer_signed_summary_incoming_cache_table [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (continuation : LayerPlainRegimeSummary → Int) :
    ((layerEnabledRegimeAssignmentListing (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val)).elements.map (fun regimes =>
        layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes.val *
          continuation (layerPlainRegimeSummary cones frees plan selected regimes.val))).sum =
    weightedTableObservation
      (layerPlainProductionIncomingTable cones plan.focus (layerRefinedProductionCachePlain cache)
        chosen fresh pickedReturn) continuation := by
  have conesMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.fst) keyMatch
  have returnMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.fst.snd) keyMatch
  have freshMatch := congrArg (fun parameter : LayerRawSelectionParameter C => parameter.snd) keyMatch
  dsimp only [layerFreshSelectionKey, layerPlainProductionSelectionKey] at conesMatch returnMatch freshMatch
  have bits : ∀ c, chosen c = true ↔ selected.val (.inl c) :=
    fun c => (Iff.of_eq (congrFun conesMatch c)).symm
  have kinds := layer_refined_production_prefix_cone_kinds cones frees plan value idle cache rep
    selected chosen bits
  rw [layer_fresh_selected_count_regime] at freshMatch
  rw [layer_signed_summary_incoming_compositions cones frees plan selected later continuation,
    layer_plain_incoming_table_observation]
  dsimp only [layerPlainProductionCacheIncoming]
  rw [freshMatch, kinds, layer_plain_selected_return_present, returnMatch]

/-- The class continuation now consumes a numeric incoming summary.
Its finite child output tables remain the semantic specification used
to prove the subsequent decreasing recursive evaluator. -/
noncomputable def layerRefinedProductionClassOutputContinuation [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b))
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (parentDirect parentReturnDirect : Nat) (layers : Nat)
    (absolute : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat)
    (summary : LayerPlainRegimeSummary) : Int :=
  weightedTableObservation
    (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
      summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn)
    (fun childKey => layerRefinedProductionShiftedChildLookup cones focus acyclic ownerWidth cache
      chosen fresh pickedReturn summary parentDirect parentReturnDirect childKey layers absolute histogram)

/-- Exact full noninitial refined signed transition: executable fresh,
cone/return and dynamic source-class tables with complete child-key shifts. -/
theorem layer_refined_production_noninitial_incoming_compiler [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (layers : Nat) (absolute : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    layerFutureRefinedSignedStep cones frees layers plan selected value absolute histogram =
    weightedTableObservation
      (layerPlainProductionIncomingTable cones plan.focus (layerRefinedProductionCachePlain cache)
        chosen fresh pickedReturn)
      (layerRefinedProductionClassOutputContinuation cones plan.focus plan.acyclic ownerWidth cache
        chosen fresh pickedReturn value.direct value.returnDirect layers absolute histogram) := by
  have compiled := layer_refined_production_signed_step_class_outputs cones frees plan selected
    value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch
    layers absolute histogram
  exact compiled.trans (layer_signed_summary_incoming_cache_table cones frees plan value idle
    cache rep selected later chosen fresh pickedReturn keyMatch
    (layerRefinedProductionClassOutputContinuation cones plan.focus plan.acyclic ownerWidth cache
      chosen fresh pickedReturn value.direct value.returnDirect layers absolute histogram))

end ReducibleFlow.Formal


module
public import LayerRefinedProductionFixedChildTableValidity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- A concrete canonical dictionary lookup is the exact count of
literal source assignments producing the joint child histogram and
added return indegree. It is not a postulated transition count. -/
theorem layer_refined_production_raw_child_lookup (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (query : LayerRefinedProductionClassKey)
    (queryFixed : layerRefinedProductionCanonicalClasses
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) query.fst = query.fst) :
    weightedTableLookup (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older)) query =
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        if layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows = layerRefinedProductionInterpretClassKey query then (1 : Int) else 0)).sum := by
  have legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep
    selected chosen fresh pickedReturn keyMatch
  have previousBound := layer_refined_production_cohort_previous_numeric_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch
  have olderBound := layer_refined_production_cohort_older_numeric_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch
  have previousEligible := layer_refined_production_cohort_numeric_return_guard frees plan selected regimes .previous
    chosen fresh pickedReturn keyMatch
  have olderEligible := layer_refined_production_cohort_numeric_return_guard frees plan selected regimes .older
    chosen fresh pickedReturn keyMatch
  have fixed := layer_refined_production_fixed_child_table_canonical cones plan.focus ownerWidth cache valid
    chosen fresh pickedReturn legal _ _ _ _ previousBound olderBound previousEligible olderEligible
  have exactSum := layer_refined_production_raw_fixed_child_emission cones frees plan selected regimes enabled
    value idle returns ownerWidth cache valid rep chosen fresh pickedReturn keyMatch
    (fun output => if output = layerRefinedProductionInterpretClassKey query then (1 : Int) else 0)
  refine Eq.trans ?_ exactSum.symm
  unfold weightedTableLookup weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  by_cases same : entry.fst = query
  · simp only [same, if_true, Int.mul_one]
  · have different : layerRefinedProductionInterpretClassKey entry.fst ≠
        layerRefinedProductionInterpretClassKey query := by
      intro equal
      apply same
      exact Prod.ext
        (layer_refined_production_canonical_fixed_histogram_injective _ entry.fst.fst query.fst
          (fixed entry member) queryFixed (congrArg Prod.fst equal))
        (congrArg (fun output : LayerRefinedPopulationObservation => output.snd) equal)
    simp only [same, different, if_false, Int.mul_zero]

theorem layer_refined_production_raw_child_lookup_count (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (query : LayerRefinedProductionClassKey)
    (queryFixed : layerRefinedProductionCanonicalClasses
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) query.fst = query.fst) :
    weightedTableLookup (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older)) query =
      (selectionSize (layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements
        (fun rows => layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows = layerRefinedProductionInterpretClassKey query) : Int) := by
  rw [layer_refined_production_raw_child_lookup cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch query queryFixed]
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  simp only [selectionSize]
  apply congrArg (fun entries : List (LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) =>
    (entries.length : Int))
  apply congrArg (fun test => (layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.filter test)
  funext row
  by_cases same : layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value row = layerRefinedProductionInterpretClassKey query <;> simp [same]

theorem layer_refined_production_raw_child_lookup_realized (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (returns : LayerReturnCounterInvariant plan value) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (query : LayerRefinedProductionClassKey)
    (queryFixed : layerRefinedProductionCanonicalClasses
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) query.fst = query.fst)
    (positive : 0 < weightedTableLookup (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older)) query) :
    ∃ rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes,
      layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows = layerRefinedProductionInterpretClassKey query := by
  rw [layer_refined_production_raw_child_lookup_count cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch query queryFixed] at positive
  exact (selection_size_positive_iff_exists (layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes) _).mp (Int.ofNat_lt.mp positive)

end ReducibleFlow.Formal


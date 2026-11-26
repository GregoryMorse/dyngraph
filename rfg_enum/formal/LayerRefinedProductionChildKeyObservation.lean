module
public import LayerRefinedProductionRawChildKeys
public import LayerRefinedProductionRawFixedChildEmission
public import LayerRefinedProductionSummaryInterfaces
public import LayerRefinedRelativeObservation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- A proof-side inverse to the joint histogram and shot observation on
canonical child keys. The executable transition continues to use its
concrete class list; this inverse is only used to transport observations. -/
noncomputable def layerRefinedProductionObservationKey (cap : Nat)
    (observation : LayerRefinedPopulationObservation) : LayerRefinedProductionClassKey :=
  if found : ∃ key : LayerRefinedProductionClassKey,
      layerRefinedProductionCanonicalClasses cap key.fst = key.fst ∧
        layerRefinedProductionInterpretClassKey key = observation then
    Classical.choose found
  else ([], 0)

theorem layer_refined_production_observation_key_fixed (cap : Nat)
    (key : LayerRefinedProductionClassKey)
    (fixed : layerRefinedProductionCanonicalClasses cap key.fst = key.fst) :
    layerRefinedProductionObservationKey cap
      (layerRefinedProductionInterpretClassKey key) = key := by
  have found : ∃ candidate : LayerRefinedProductionClassKey,
      layerRefinedProductionCanonicalClasses cap candidate.fst = candidate.fst ∧
        layerRefinedProductionInterpretClassKey candidate =
          layerRefinedProductionInterpretClassKey key := ⟨key, fixed, rfl⟩
  unfold layerRefinedProductionObservationKey
  rw [dite_eq_left found]
  have chosen := Classical.choose_spec found
  have same := chosen.2
  exact Prod.ext
    (layer_refined_production_canonical_fixed_histogram_injective cap _ _
      chosen.1 fixed (congrArg Prod.fst same))
    (congrArg (fun output : LayerRefinedPopulationObservation => output.snd) same)

/-- Every literal source-row continuation may be evaluated directly at
the concrete canonical child key. This is the full joint class dictionary
bridge required before binding signed incoming packets to recursive calls. -/
theorem layer_refined_production_raw_child_key_observation (cones : FiniteListing C)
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
    (continuation : LayerRefinedProductionClassKey → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
        continuation (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled
          value ownerWidth cache chosen fresh pickedReturn rows))).sum =
    weightedTableObservation
      (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older)) continuation := by
  let cap := layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn
  let observation := fun output : LayerRefinedPopulationObservation =>
    continuation (layerRefinedProductionObservationKey cap output)
  have bridge := layer_refined_production_raw_fixed_child_emission cones frees plan selected
    regimes enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn
    keyMatch observation
  have rowsEqual :
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          observation (layerRefinedProductionRawSourceEmissionObservation cones frees plan
            selected regimes enabled value rows))).sum =
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          continuation (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled
            value ownerWidth cache chosen fresh pickedReturn rows))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    unfold observation
    rw [layer_refined_production_raw_child_key_interpretation cones frees plan selected regimes
      enabled value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows]
    rw [layer_refined_production_observation_key_fixed cap _
      (layer_refined_production_raw_child_key_canonical cones frees plan selected regimes
        enabled value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows)]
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
  have fixed := layer_refined_production_fixed_child_table_canonical cones plan.focus ownerWidth
    cache valid chosen fresh pickedReturn legal _ _ _ _ previousBound olderBound
    previousEligible olderEligible
  have tableEqual :
      weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
          (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
          (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
          (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older))
        (fun key => observation (layerRefinedProductionInterpretClassKey key)) =
      weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
          (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
          (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
          (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older)) continuation := by
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    exact congrArg (fun value => entry.snd * continuation value)
      (layer_refined_production_observation_key_fixed cap entry.fst (fixed entry member))
  exact rowsEqual.symm.trans (bridge.trans tableEqual)

/-- One enabled signed incoming branch and all its physical source rows
compile to the same concrete child-key dictionary used by the numerical
incoming summary. Every joint histogram and shot coordinate is retained. -/
theorem layer_refined_production_signed_summary_child_key_observation
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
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
    (continuation : LayerRefinedProductionClassKey → Int) :
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
      ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes).elements.map (fun rows =>
          continuation (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled
            value ownerWidth cache chosen fresh pickedReturn rows))).sum =
    layerRegimeAssignmentSign (layerNextTargetListing cones frees selected.val) regimes *
      weightedTableObservation
        (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).previousTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).olderTargets
          (layerPlainRegimeSummary cones frees plan selected regimes).previousReturn
          (layerPlainRegimeSummary cones frees plan selected regimes).olderReturn)
        continuation := by
  have bridge := layer_refined_production_raw_child_key_observation cones frees plan selected
    regimes enabled value idle returns ownerWidth cache valid rep chosen fresh pickedReturn
    keyMatch continuation
  obtain ⟨previousTargets, olderTargets⟩ :=
    layer_refined_production_cohort_summary_targets cones frees plan selected regimes
  obtain ⟨previousReturn, olderReturn⟩ :=
    layer_refined_production_cohort_summary_return cones frees plan selected regimes
  rw [previousTargets, olderTargets, previousReturn, olderReturn] at bridge
  exact congrArg (fun total => layerRegimeAssignmentSign
    (layerNextTargetListing cones frees selected.val) regimes * total) bridge

/-- The concrete child-key shot coordinate is precisely the newly
stored return indegree of this literal raw branch. -/
theorem layer_refined_production_raw_child_stored_shot_increment
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerTrackedReturnIndegree frees
      (layerRawTrackedNext cones frees plan selected
        (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) =
    layerTrackedReturnIndegree frees value +
      (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value
        ownerWidth cache chosen fresh pickedReturn rows).snd := by
  rw [layer_current_degree_values_raw]
  unfold layerRefinedProductionRawChildKey
  rw [layer_refined_production_raw_source_emission_observation]
  exact layer_refined_production_source_rows_return_indegree cones frees plan selected
    regimes value rows

/-- Restoring old shots before a parent output shift is the same as
restoring the actual raw child's shots after its exact emitted increment. -/
theorem layer_refined_production_raw_child_relative_query_shift
    (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (direct : Nat) (returnDirect : Bool) (key : Nat × Nat × Bool) :
    layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value)
      (layerPlainKeyShift
        (direct, (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled
          value ownerWidth cache chosen fresh pickedReturn rows).snd, returnDirect) key) =
    layerPlainKeyShift (direct, 0, returnDirect)
      (layerRefinedRelativeQuery
        (layerTrackedReturnIndegree frees
          (layerRawTrackedNext cones frees plan selected
            (layerCurrentRowsConfiguration plan selected regimes enabled rows) value)) key) := by
  rw [layer_refined_production_raw_child_stored_shot_increment cones frees plan selected
    regimes enabled value ownerWidth cache chosen fresh pickedReturn rows]
  exact layer_refined_relative_query_shift _ _ direct returnDirect key

end ReducibleFlow.Formal


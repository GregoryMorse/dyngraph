module
public import LayerRefinedProductionActualChildDegreeBound

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type} {K : Type w}

open Classical

/-- Any nonzero concrete lookup inherits a property proved for every
stored key; duplicate entries and signed weights are allowed. -/
theorem weighted_table_nonzero_lookup_key_property [DecidableEq K]
    (table : FiniteWeightedTable K) (allowed : K → Prop)
    (property : WeightedTableKeyProperty allowed table) (key : K)
    (nonzero : weightedTableLookup table key ≠ 0) : allowed key := by
  apply Classical.byContradiction
  intro absent
  have terms : ∀ entry, entry ∈ table →
      entry.snd * (if entry.fst = key then (1 : Int) else 0) = 0 := by
    intro entry member
    have different : entry.fst ≠ key := fun same => absent (same ▸ property entry member)
    rw [if_neg different, Int.mul_zero]
  exact nonzero ((congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_integer table))

/-- The actual child key is constructed from finite tracked source
tags and the literal return-indegree increment, not a selected graph. -/
noncomputable def layerRefinedProductionRawChildKey (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerRefinedProductionClassKey :=
  ((layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected)
    (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows)
    (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn)).olderPhysical,
    (layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows).snd)

theorem layer_refined_production_raw_child_key_canonical (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerRefinedProductionCanonicalClasses
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn)
      (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows).fst = (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows).fst := by
  have bounded : LayerRefinedProductionClassesBounded
      (layerRefinedProductionSourceEntries
        (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older)
        (fun source => layerRefinedProductionTrackedSourceTag
          (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) source.val))
      (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn) :=
    layer_refined_production_source_entries_bound _ _ _
      (fun source => layer_refined_production_literal_child_degree_bound cones frees plan selected regimes value
        idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows source.val source.property)
  exact layer_refined_production_canonical_idempotent _ _ bounded

theorem layer_refined_production_raw_child_key_interpretation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerRefinedProductionRawSourceEmissionObservation cones frees plan selected regimes enabled value rows =
      layerRefinedProductionInterpretClassKey (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows) := by
  have childRep := layer_refined_production_literal_child_owner_cache_rep cones frees plan selected regimes value idle
    ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows
  apply Prod.ext
  · funext output
    change selectionSize
      (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
      (fun source => layerRefinedProductionTrackedSourceTag
        (layerRawTrackedNext cones frees plan selected
          (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) source.val = output) = _
    rw [layer_current_degree_values_raw]
    exact childRep.olderPhysical output
  · rfl

theorem layer_refined_production_raw_child_key_lookup_positive (cones : FiniteListing C)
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
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    0 < weightedTableLookup (layerRefinedProductionFixedChildClassTable cones ownerWidth cache chosen fresh pickedReturn
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older)) (layerRefinedProductionRawChildKey cones frees plan selected regimes enabled value ownerWidth cache
        chosen fresh pickedReturn rows) := by
  have canonical := layer_refined_production_raw_child_key_canonical cones frees plan selected regimes enabled
    value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows
  rw [layer_refined_production_raw_child_lookup_count cones frees plan selected regimes enabled value idle returns ownerWidth cache valid rep
    chosen fresh pickedReturn keyMatch _ canonical]
  apply Int.ofNat_lt.mpr
  exact (selection_size_positive_iff_exists (layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
        (LayerNextProfiles plan selected.val) regimes) _).mpr
    ⟨rows, layer_refined_production_raw_child_key_interpretation cones frees plan selected regimes enabled
      value idle ownerWidth cache valid rep chosen fresh pickedReturn keyMatch rows⟩

end ReducibleFlow.Formal


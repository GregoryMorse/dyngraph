module
public import LayerRefinedProductionRawChildLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_refined_production_placed_source_degree_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (source : F) (placed : LayerRefinedProductionPlacedSource plan source) :
    value.degree source ≤ ownerWidth - layerRefinedProductionCacheRemaining cones cache := by
  rcases (layer_refined_production_placed_cohort_split plan source).mp placed with previous | older
  · rw [(rep.previousZero source previous.2).1]
    exact Nat.zero_le _
  · exact layer_refined_production_source_bound_of_counts
      (layerRefinedProductionCohortSourceListing frees plan .older)
      (fun source => layerRefinedProductionTrackedSourceTag value source.val) cache.olderPhysical
      rep.olderPhysical _ valid.degreeBound ⟨source, older⟩

theorem layer_refined_production_literal_added_degree_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (source : F) (row : LayerCurrentSourceTargets plan selected.val regimes source → Prop) :
    (layerCurrentDegreeTag cones frees plan selected.val regimes source row).fst.val ≤
      layerPlainProductionSelectedSize cones chosen fresh pickedReturn := by
  have bounded := selection_size_bound (layerNextTargetListing cones frees selected.val).elements
    (fun target => LevelPhysicalNode plan.ret target.val ∧
      subsetExtension (LayerRegimeFreeAllowed (LayerNextProfiles plan selected.val) regimes source) row target)
  rw [← layer_current_source_degree_actual cones frees plan selected.val regimes source row,
    layer_plain_selected_target_size_key cones frees plan selected chosen fresh pickedReturn keyMatch] at bounded
  exact bounded

/-- The literal child's degree cutoff follows from the parent's cache
and actual selected targets, not from numerical dictionary support. -/
theorem layer_refined_production_literal_child_degree_bound (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (source : F) (older : LayerRefinedProductionCohortSource (layerSelectionSuccessor plan selected) .older source) :
    (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows).degree source ≤
      layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn := by
  have placed := (layer_refined_production_next_older_source plan selected source).mp older
  have beforeBound := layer_refined_production_placed_source_degree_bound cones frees plan value
    ownerWidth cache valid rep source placed
  have addedBound := layer_refined_production_literal_added_degree_bound cones frees plan selected regimes
    chosen fresh pickedReturn keyMatch source (rows source)
  have legal := layer_refined_production_prefix_actual_selection_legal frees plan value idle cache rep selected
    chosen fresh pickedReturn keyMatch
  have budget := layer_refined_production_owner_degree_budget cones plan.focus ownerWidth cache valid.remainingBound
    chosen fresh [] pickedReturn legal (layerPlainProductionSelectedSize cones chosen fresh pickedReturn) (Nat.le_refl _)
  exact Nat.le_trans (Nat.add_le_add beforeBound addedBound) budget

theorem layer_refined_production_literal_child_owner_cache_rep (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey chosen fresh pickedReturn)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerRefinedProductionPrefixRep frees (layerSelectionSuccessor plan selected)
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows)
      (layerRefinedProductionCacheOfPrefix frees (layerSelectionSuccessor plan selected)
        (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows)
        (layerRefinedProductionFixedChildCap cones ownerWidth cache chosen fresh pickedReturn)) :=
  layer_refined_production_prefix_rep_construct frees _ _ _
    (layer_refined_production_raw_child_previous_zero cones frees plan selected regimes value idle rows)
    (layer_refined_production_literal_child_degree_bound cones frees plan selected regimes value idle ownerWidth
      cache valid rep chosen fresh pickedReturn keyMatch rows)

end ReducibleFlow.Formal


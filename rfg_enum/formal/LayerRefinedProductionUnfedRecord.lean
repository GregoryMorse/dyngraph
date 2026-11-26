module
public import LayerRefinedProductionMemoRoot
public import LayerPlainProductionUnfedRecord

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

/-- The cache's zero previous physical count rules out every literal
physical previous source; a placed virtual return cannot supply coverage. -/
theorem layer_refined_production_no_previous_physical_source (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (empty : cache.previousPhysical = 0) (source : F) (physical : plan.ret ≠ some source) :
    ¬ (0 < plan.position (.inr source) ∧ plan.position (.inr source) = plan.depth) := by
  intro previous
  have cohort := (layer_placement_cohort_previous plan (.inr source)).mpr previous
  have positive := finite_listing_positive
    (layerRefinedProductionCohortSourceListing frees plan .previous) ⟨source, physical, cohort⟩
  have counted := rep.previousPhysical
  omega

/-- The displayed noprevf guard follows from a good literal column
configuration, the exact cache and the exact selected record key. -/
theorem layer_refined_production_unfed_good_record_check [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (later : 0 < plan.depth) (empty : cache.previousPhysical = 0)
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache))
    (selected : LayerNextSelection plan)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd)
    (config : LayerGoodNextConfiguration plan selected.val) :
    layerPlainProductionUnfedRecordCheck cones plan.focus (layerRefinedProductionCachePlain cache)
      record.val = true := by
  have noPrevious := layer_refined_production_no_previous_physical_source frees plan value cache rep empty
  have noFree := layer_next_no_physical_previous_selects_no_free plan selected.val later noPrevious config
  have components := layer_refined_production_selection_key_components frees plan selected
    record.val.fst.fst record.val.snd.val record.val.fst.snd keyMatch
  have freshZero : selectionSize frees.elements
      (fun source => selected.val (.inr source) ∧ plan.ret ≠ some source) = 0 :=
    (selection_size_zero_iff_absent frees _).mpr (fun source chosen => noFree source chosen.1)
  have noReturn : layerSelectionReturnBit plan selected.val = false := by
    simp [layerSelectionReturnBit, noFree]
  apply (layer_plain_unfed_record_check_iff cones plan.focus (layerRefinedProductionCachePlain cache)
    record.val).mpr
  refine ⟨components.2.1.symm.trans freshZero, components.2.2.symm.trans noReturn, ?_⟩
  intro cone chosen
  have picked : selected.val (.inl cone) :=
    of_decide_eq_true ((congrFun components.1 cone).trans chosen)
  obtain ⟨source, edge, previous⟩ := layer_next_no_physical_previous_forced plan selected.val later
    noPrevious config ⟨.inl cone, picked⟩
  simp only [layerPlainProductionForcedPreviousCheck, layer_plain_production_any_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨source, edge, ?_⟩
  change cache.previousCones source = true
  rw [rep.previousCones]
  exact decide_eq_true ((layer_placement_cohort_previous plan (.inl source)).mpr previous)

theorem layer_refined_production_rejected_record_no_good [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache))
    (rejected : layerPlainProductionFedRecordCheck cones plan.focus (layerRefinedProductionCachePlain cache)
      record.val ≠ true)
    (selected : LayerNextSelection plan)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd)
    (config : LayerGoodNextConfiguration plan selected.val) : False := by
  have checks : layerPlainProductionCacheFirstCheck cones (layerRefinedProductionCachePlain cache) ≠ true ∧
      ¬ 0 < cache.previousPhysical ∧
      layerPlainProductionUnfedRecordCheck cones plan.focus (layerRefinedProductionCachePlain cache) record.val ≠ true := by
    simp only [Ne, layerPlainProductionFedRecordCheck, Bool.or_eq_true, decide_eq_true_eq, not_or] at rejected
    exact ⟨rejected.1.1, rejected.1.2, rejected.2⟩
  have phase := layer_refined_production_prefix_first_projection frees plan value idle cache rep occupied
  have later : 0 < plan.depth := by
    have nonzero : plan.depth ≠ 0 :=
      fun zero => checks.1 ((layer_plain_cache_first_check_iff cones _).mpr (phase.mpr zero))
    omega
  exact checks.2.2 (layer_refined_production_unfed_good_record_check cones frees plan value cache rep
    later (by omega) record selected keyMatch config)

/-- Rejected records vanish for arbitrary full configuration weights,
so pruning preserves every degree, shot and future-output statistic. -/
theorem layer_refined_production_rejected_record_signed_zero [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (occupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan frees plan value))
    (record : LayerPlainProductionRecord cones plan.focus (layerRefinedProductionCachePlain cache))
    (rejected : layerPlainProductionFedRecordCheck cones plan.focus (layerRefinedProductionCachePlain cache)
      record.val ≠ true)
    (selected : LayerNextSelection plan)
    (keyMatch : layerFreshSelectionKey frees plan selected =
      layerPlainProductionSelectionKey record.val.fst.fst record.val.snd.val record.val.fst.snd)
    (weight : LayerIncomingConfiguration (LayerNextProfiles plan selected.val) → Int) :
    layerNextSignedRowsSum cones frees plan selected weight = 0 := by
  have empty : (layerGoodConfigurationListing (layerNextTargetListing cones frees selected.val) frees
      (LayerNextProfiles plan selected.val)).elements = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro config _
    exact layer_refined_production_rejected_record_no_good cones frees plan value idle cache rep
      occupied record rejected selected keyMatch config
  rw [layer_next_signed_rows_sum_good, empty]
  rfl

/-- At every layer count and full histogram, the numerical child
dictionary of a rejected record has exactly zero continuation count. -/
theorem layer_refined_production_rejected_record_layer_zero [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C)
    (acyclic : Acyclic (fun a b => focus a = some b)) (ownerWidth : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus ownerWidth cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (rejected : layerPlainProductionFedRecordCheck cones focus (layerRefinedProductionCachePlain cache)
      record.val ≠ true)
    (layers : Nat) (key : Nat × Nat × Bool) (histogram : (Nat × Bool) → Nat) :
    weightedTableObservation (layerRefinedProductionRecordChildTable cones focus ownerWidth cache valid record)
      (fun child => layerRefinedProductionRelativeChildDataLookup cones focus acyclic ownerWidth
        layers key histogram child.val) = 0 := by
  let plan := layerRefinedCanonicalPlan cones focus acyclic cache valid.plain
  let value := layerRefinedCanonicalValues cache
  let frees := layerRefinedCanonicalSourceListing cache
  have idle := layer_refined_canonical_idle cones focus acyclic cache valid.plain
  have returns := layer_refined_canonical_return_invariant cones focus acyclic ownerWidth cache valid
  have rep := layer_refined_canonical_prefix_rep cones focus acyclic ownerWidth cache valid
  have occupied := layer_refined_canonical_occupied cones focus acyclic ownerWidth cache valid
  let selected := layerRefinedProductionRecordSample cones frees plan value idle cache rep record
  have keyMatch := layer_refined_production_record_sample_key cones frees plan value idle cache rep record
  have compiled := layer_refined_production_selected_record_child_lookup cones frees plan value idle returns
    ownerWidth cache valid rep occupied record selected keyMatch layers key histogram
  have zero := layer_refined_production_rejected_record_signed_zero cones frees plan value idle cache rep
    occupied record rejected selected keyMatch (fun config => layerFutureRefinedTable cones frees layers
      (layerSelectionSuccessor plan selected) (layerRawTrackedNext cones frees plan selected config
        (layerRelativeRefinedValue value)) (layerRefinedRelativeQuery (layerTrackedReturnIndegree frees value) key)
      histogram)
  dsimp only [plan] at compiled
  simp only [layer_refined_canonical_plan_focus] at compiled
  exact compiled.symm.trans zero

end ReducibleFlow.Formal


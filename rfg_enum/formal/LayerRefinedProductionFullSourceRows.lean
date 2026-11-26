module
public import LayerRefinedProductionActualBothCohortEmission

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_cohort_sources_disjoint (plan : LayerPrefixPlan C F) (source : F)
    (older : LayerRefinedProductionCohortSource plan .older source) :
    ¬ LayerRefinedProductionCohortSource plan .previous source := by
  intro previous
  have impossible := previous.2.symm.trans older.2
  cases impossible

/-- Every nonempty actual allowed-target domain is an already placed
physical source. Every other source therefore has exactly one row. -/
theorem layer_refined_production_blocked_source_target (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (source : F) (notPrevious : ¬ LayerRefinedProductionCohortSource plan .previous source)
    (notOlder : ¬ LayerRefinedProductionCohortSource plan .older source)
    (target : LayerCurrentSourceTargets plan selected regimes source) : False := by
  have placed : LayerRefinedProductionPlacedSource plan source :=
    ⟨target.property.1.2, (layer_placement_cohort_active plan (.inr source)).mpr target.property.1.1⟩
  rcases (layer_refined_production_placed_cohort_split plan source).mp placed with previous | older
  · exact notPrevious previous
  · exact notOlder older

def layerRefinedProductionFullRowsToCohorts (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected) regimes) :
    LayerRefinedProductionActualCohortRows plan selected regimes .previous ×
      LayerRefinedProductionActualCohortRows plan selected regimes .older :=
  (fun source => rows source.val, fun source => rows source.val)

noncomputable def layerRefinedProductionCohortsToFullRows (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (rows : LayerRefinedProductionActualCohortRows plan selected regimes .previous ×
      LayerRefinedProductionActualCohortRows plan selected regimes .older) :
    LayerRegimeSourceRows (LayerNextProfiles plan selected) regimes :=
  fun source => if previous : LayerRefinedProductionCohortSource plan .previous source then rows.fst ⟨source, previous⟩
    else if older : LayerRefinedProductionCohortSource plan .older source then rows.snd ⟨source, older⟩
    else fun _ => False

theorem layer_refined_production_cohorts_to_full_rows_inverse (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected) regimes) :
    layerRefinedProductionCohortsToFullRows plan selected regimes
      (layerRefinedProductionFullRowsToCohorts plan selected regimes rows) = rows := by
  funext source
  by_cases previous : LayerRefinedProductionCohortSource plan .previous source
  · simp only [layerRefinedProductionCohortsToFullRows, dif_pos previous, layerRefinedProductionFullRowsToCohorts]
  · by_cases older : LayerRefinedProductionCohortSource plan .older source
    · simp only [layerRefinedProductionCohortsToFullRows, dif_neg previous, dif_pos older,
        layerRefinedProductionFullRowsToCohorts]
    · funext target
      exact False.elim (layer_refined_production_blocked_source_target plan selected regimes source previous older target)

theorem layer_refined_production_full_rows_to_cohorts_inverse (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (rows : LayerRefinedProductionActualCohortRows plan selected regimes .previous ×
      LayerRefinedProductionActualCohortRows plan selected regimes .older) :
    layerRefinedProductionFullRowsToCohorts plan selected regimes
      (layerRefinedProductionCohortsToFullRows plan selected regimes rows) = rows := by
  apply Prod.ext
  · funext source
    change (if previous : LayerRefinedProductionCohortSource plan .previous source.val then rows.fst ⟨source.val, previous⟩
      else if older : LayerRefinedProductionCohortSource plan .older source.val then rows.snd ⟨source.val, older⟩
      else fun _ => False) = rows.fst source
    rw [dif_pos source.property]
  · funext source
    change (if previous : LayerRefinedProductionCohortSource plan .previous source.val then rows.fst ⟨source.val, previous⟩
      else if older : LayerRefinedProductionCohortSource plan .older source.val then rows.snd ⟨source.val, older⟩
      else fun _ => False) = rows.snd source
    rw [dif_neg (layer_refined_production_cohort_sources_disjoint plan source.val source.property),
      dif_pos source.property]

noncomputable def layerRefinedProductionFullRowsCohortLabels (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) :
    LabelIso (LayerRegimeSourceRows (LayerNextProfiles plan selected) regimes)
      (LayerRefinedProductionActualCohortRows plan selected regimes .previous ×
        LayerRefinedProductionActualCohortRows plan selected regimes .older) where
  forward := layerRefinedProductionFullRowsToCohorts plan selected regimes
  backward := layerRefinedProductionCohortsToFullRows plan selected regimes
  left_inverse := layer_refined_production_cohorts_to_full_rows_inverse plan selected regimes
  right_inverse := layer_refined_production_full_rows_to_cohorts_inverse plan selected regimes

theorem layer_refined_production_full_source_rows_cohort_sum (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime)
    (observe : (LayerRefinedProductionActualCohortRows plan selected regimes .previous ×
      LayerRefinedProductionActualCohortRows plan selected regimes .older) → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected)
      (LayerNextProfiles plan selected) regimes).elements.map
        (fun rows => observe (layerRefinedProductionFullRowsToCohorts plan selected regimes rows))).sum =
    ((productListing
      (layerRefinedProductionActualCohortRowsListing cones frees plan selected regimes .previous)
      (layerRefinedProductionActualCohortRowsListing cones frees plan selected regimes .older)).elements.map observe).sum :=
  weighted_sum_relabel_integer _ _
    (layerRefinedProductionFullRowsCohortLabels plan selected regimes) _ _ (fun _ => rfl)

/-- Whole literal source families, including their uniquely blocked
unplaced/virtual-return rows, agree with the numerical cache compiler. -/
theorem layer_refined_production_full_source_cache_emission (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRegimeSourceRowsListing frees (layerNextTargetListing cones frees selected.val)
      (LayerNextProfiles plan selected.val) regimes).elements.map
      (fun rows => observe (layerRefinedPopulationObservationAdd
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).fst)
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).snd)))).sum =
    weightedTableObservation
      (layerRefinedProductionCacheClassTable cones ownerWidth cache
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older))
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) :=
  (layer_refined_production_full_source_rows_cohort_sum cones frees plan selected.val regimes
    (fun rows => observe (layerRefinedPopulationObservationAdd
      (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value rows.fst)
      (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value rows.snd)))).trans
    (layer_refined_production_actual_both_cohort_cache_emission cones frees plan selected regimes value returns
      ownerWidth cache valid rep observe)

end ReducibleFlow.Formal



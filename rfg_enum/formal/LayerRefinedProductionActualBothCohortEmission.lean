module
public import LayerRefinedProductionActualCohortEmission

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {C : Type u} {F : Type w}

def layerRefinedProductionPairLabels {A : Type u} {B : Type w} {D : Type z} {E : Type q}
    (first : LabelIso A D) (second : LabelIso B E) : LabelIso (A × B) (D × E) where
  forward := fun pair => (first.forward pair.fst, second.forward pair.snd)
  backward := fun pair => (first.backward pair.fst, second.backward pair.snd)
  left_inverse := fun pair => Prod.ext (first.left_inverse pair.fst) (second.left_inverse pair.snd)
  right_inverse := fun pair => Prod.ext (first.right_inverse pair.fst) (second.right_inverse pair.snd)

open Classical

/-- Actual regime-eligible subsets of every previous and older physical
source feed the numerical cache class table with exactly their updated
degree/shot histogram and added return-shot total. -/
theorem layer_refined_production_actual_both_cohort_cache_emission (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (ownerWidth : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones plan.focus ownerWidth cache)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((productListing
      (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .previous)
      (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .older)).elements.map
      (fun rows => observe (layerRefinedPopulationObservationAdd
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value rows.fst)
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value rows.snd)))).sum =
    weightedTableObservation
      (layerRefinedProductionCacheClassTable cones ownerWidth cache
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous).elements.length
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older).elements.length
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older))
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  let previousLabels := layerRefinedProductionActualCohortRowsLabels
    plan selected regimes .previous (by decide) value returns
  let olderLabels := layerRefinedProductionActualCohortRowsLabels
    plan selected regimes .older (by decide) value returns
  let labels := layerRefinedProductionPairLabels previousLabels olderLabels
  have transported := weighted_sum_relabel_integer
    (productListing
      (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .previous)
      (layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes .older))
    (productListing
      (layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan .previous)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous))
      (layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan .older)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older))) labels
    (fun rows => observe (layerRefinedPopulationObservationAdd
      (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value rows.fst)
      (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value rows.snd)))
    (fun rows => observe (layerRefinedPopulationObservationAdd
      (layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan .previous)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .previous)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .previous) rows.fst)
      (layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan .older)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes .older)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes .older) rows.snd)))
    (fun rows => congrArg observe (by
      rw [layer_refined_production_actual_cohort_rows_observation cones frees plan selected regimes
        .previous (by decide) value returns rows.fst,
        layer_refined_production_actual_cohort_rows_observation cones frees plan selected regimes
        .older (by decide) value returns rows.snd]
      rfl))
  exact transported.trans (layer_refined_production_prefix_source_rows_cache_table cones frees plan value
    ownerWidth cache valid rep _ _ _ _ observe)

end ReducibleFlow.Formal



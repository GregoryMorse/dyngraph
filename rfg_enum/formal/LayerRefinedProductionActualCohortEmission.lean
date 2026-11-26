module
public import LayerRefinedProductionActualCohortRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_nonzero_add_bit (count : Nat) (bit : Bool) :
    decide (count + bitValue bit ≠ 0) = (decide (count ≠ 0) || bit) := by
  cases bit <;> by_cases zero : count = 0 <;> simp [bitValue, zero]

noncomputable def layerRefinedProductionActualSourceEmissionTag (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (value : LayerTrackedValues F)
    (source : F) (row : LayerCurrentSourceTargets plan selected regimes source → Prop) : Nat × Bool :=
  let added := layerCurrentDegreeTag cones frees plan selected regimes source row
  (value.degree source + added.fst.val, decide (value.returnShots source + bitValue added.snd ≠ 0))

theorem layer_refined_production_actual_cohort_row_degree (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source})
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (row : LayerCurrentSourceTargets plan selected.val regimes source.val → Prop) :
    (layerCurrentDegreeTag cones frees plan selected.val regimes source.val row).fst.val =
      selectionSize (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort).elements
        ((layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns).forward row).val.fst :=
  layer_refined_production_outgoing_targets_degree
    (subtypeListing (layerCurrentSourceTargetListing cones frees plan selected.val regimes source.val)
      (LayerCurrentSourcePhysical plan selected.val regimes source.val))
    (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
    (layerRefinedProductionCohortTargetLabels plan selected.val regimes cohort active source) _ _
    (layer_refined_production_cohort_old_shot_eligible plan selected regimes cohort active source value returns)
    ((layerCurrentSourceRowLabels plan selected.val regimes source.val).forward row)

theorem layer_refined_production_actual_cohort_row_shot (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source})
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (row : LayerCurrentSourceTargets plan selected.val regimes source.val → Prop) :
    (layerCurrentDegreeTag cones frees plan selected.val regimes source.val row).snd =
      ((layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns).forward row).val.snd := rfl

/-- The compiler's OR-ed shot flag is exactly the nonzero flag of the
literal accumulated integer shot counter, not a guessed surrogate. -/
theorem layer_refined_production_actual_cohort_row_class (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (source : {source // LayerRefinedProductionCohortSource plan cohort source})
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (row : LayerCurrentSourceTargets plan selected.val regimes source.val → Prop) :
    layerRefinedProductionActualSourceEmissionTag cones frees plan selected.val regimes value source.val row =
      layerRefinedLiteralRowClass
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
        (layerRefinedProductionTrackedSourceTag value source.val).fst
        (layerRefinedProductionTrackedSourceTag value source.val).snd
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)
        ((layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns).forward row) := by
  apply Prod.ext
  · exact congrArg (fun added => value.degree source.val + added)
      (layer_refined_production_actual_cohort_row_degree cones frees plan selected regimes cohort active source value returns row)
  · change decide (value.returnShots source.val + bitValue
        (layerCurrentDegreeTag cones frees plan selected.val regimes source.val row).snd ≠ 0) =
      (decide (value.returnShots source.val ≠ 0) ||
        ((layerRefinedProductionActualCohortRowLabels plan selected regimes cohort active source value returns).forward row).val.snd)
    rw [layer_refined_production_actual_cohort_row_shot cones frees plan selected regimes cohort active source value returns row]
    exact layer_refined_production_nonzero_add_bit _ _

noncomputable def layerRefinedProductionActualCohortRowsObservation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (cohort : LayerPlacementCohort)
    (value : LayerTrackedValues F) (rows : LayerRefinedProductionActualCohortRows plan selected regimes cohort) :
    LayerRefinedPopulationObservation :=
  ((fun output => selectionSize (layerRefinedProductionCohortSourceListing frees plan cohort).elements
    (fun source => layerRefinedProductionActualSourceEmissionTag cones frees plan selected regimes value source.val
      (rows source) = output)),
    ((layerRefinedProductionCohortSourceListing frees plan cohort).elements.map (fun source =>
      bitValue (layerCurrentDegreeTag cones frees plan selected regimes source.val (rows source)).snd)).sum)

theorem layer_refined_production_actual_cohort_rows_observation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (rows : LayerRefinedProductionActualCohortRows plan selected.val regimes cohort) :
    layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes cohort value rows =
      layerRefinedProductionSourceRowsObservation (layerRefinedProductionCohortSourceListing frees plan cohort)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)
        ((layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns).forward rows) := by
  apply Prod.ext
  · funext output
    apply congrArg (selectionSize (layerRefinedProductionCohortSourceListing frees plan cohort).elements)
    funext source
    exact congrArg (fun tag => tag = output)
      (layer_refined_production_actual_cohort_row_class cones frees plan selected regimes cohort active source value returns (rows source))
  · apply congrArg List.sum
    apply List.map_congr_left
    intro source _
    exact congrArg bitValue
      (layer_refined_production_actual_cohort_row_shot cones frees plan selected regimes cohort active source value returns (rows source))

theorem layer_refined_production_actual_cohort_emission_sum (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (cohort : LayerPlacementCohort) (active : cohort ≠ .unplaced)
    (value : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan value)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedProductionActualCohortRowsListing cones frees plan selected.val regimes cohort).elements.map
      (fun rows => observe (layerRefinedProductionActualCohortRowsObservation
        cones frees plan selected.val regimes cohort value rows))).sum =
    ((layerRefinedProductionSourceRowsListing (layerRefinedProductionCohortSourceListing frees plan cohort)
      (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
      (fun source => layerRefinedProductionTrackedSourceTag value source.val)
      (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort)).elements.map
      (fun rows => observe (layerRefinedProductionSourceRowsObservation
        (layerRefinedProductionCohortSourceListing frees plan cohort)
        (layerRefinedProductionCohortTargetListing cones frees plan selected.val regimes cohort)
        (fun source => layerRefinedProductionTrackedSourceTag value source.val)
        (layerRefinedProductionCohortReturnEligible plan selected.val regimes cohort) rows))).sum :=
  weighted_sum_relabel_integer _ _
    (layerRefinedProductionActualCohortRowsLabels plan selected regimes cohort active value returns) _ _
    (fun rows => congrArg observe
      (layer_refined_production_actual_cohort_rows_observation cones frees plan selected regimes cohort active value returns rows))

end ReducibleFlow.Formal


module
public import LayerRefinedProductionFullSourceRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_next_older_source (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (source : F) :
    LayerRefinedProductionCohortSource (layerSelectionSuccessor plan selected) .older source ↔
      LayerRefinedProductionPlacedSource plan source := by
  unfold LayerRefinedProductionCohortSource LayerRefinedProductionPlacedSource layerSelectionSuccessor
  rw [layer_placement_cohort_next]
  by_cases chosen : selected.val (.inr source)
  · have unplaced := (layer_placement_cohort_unplaced plan (.inr source)).mpr
      (selected.property.1 (.inr source) chosen)
    simp [chosen, unplaced]
  · cases layerPlacementCohort plan (.inr source) <;> simp [chosen]
    all_goals rfl

theorem layer_refined_production_next_older_tag_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (tag : F → Nat × Bool) (output : Nat × Bool) :
    selectionSize (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
      (fun source => tag source.val = output) =
    selectionSize (layerRefinedProductionPlacedSourceListing frees plan).elements
      (fun source => tag source.val = output) := by
  rw [layerRefinedProductionCohortSourceListing, layerRefinedProductionPlacedSourceListing,
    layer_refined_production_restricted_tag_count, layer_refined_production_restricted_tag_count]
  apply congrArg (selectionSize frees.elements)
  funext source
  exact propext (and_congr (layer_refined_production_next_older_source plan selected source) Iff.rfl)

noncomputable def layerRefinedProductionSourceRowsValues (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerTrackedValues F :=
  layerCurrentDegreeValues cones frees plan selected regimes value
    (fun source => layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source))

theorem layer_refined_production_source_rows_values_tag (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes)
    (source : F) :
    layerRefinedProductionTrackedSourceTag
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) source =
      layerRefinedProductionActualSourceEmissionTag cones frees plan selected.val regimes value source (rows source) := rfl

noncomputable def layerRefinedProductionSourceRowsOlderObservation (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    (Nat × Bool) → Nat :=
  fun output => selectionSize
    (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
    (fun source => layerRefinedProductionTrackedSourceTag
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) source.val = output)

/-- The compiler histogram is the literal successor older population,
not merely a histogram on the old placement labels. -/
theorem layer_refined_production_source_rows_next_older_histogram (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerRefinedProductionSourceRowsOlderObservation cones frees plan selected regimes value rows =
      (layerRefinedPopulationObservationAdd
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).fst)
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).snd)).fst := by
  funext output
  unfold layerRefinedProductionSourceRowsOlderObservation
  rw [layer_refined_production_next_older_tag_count, layer_refined_production_placed_tag_count]
  rfl

theorem layer_refined_production_raw_next_older_histogram (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    (fun output => selectionSize
      (layerRefinedProductionCohortSourceListing frees (layerSelectionSuccessor plan selected) .older).elements
      (fun source => layerRefinedProductionTrackedSourceTag
        (layerRawTrackedNext cones frees plan selected
          (layerCurrentRowsConfiguration plan selected regimes enabled rows) value) source.val = output)) =
      layerRefinedProductionSourceRowsOlderObservation cones frees plan selected regimes value rows := by
  rw [layer_current_degree_values_raw]
  rfl

theorem layer_refined_production_blocked_source_shot (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (source : F)
    (notPrevious : ¬ LayerRefinedProductionCohortSource plan .previous source)
    (notOlder : ¬ LayerRefinedProductionCohortSource plan .older source)
    (row : LayerCurrentSourceTargets plan selected regimes source → Prop) :
    (layerCurrentDegreeTag cones frees plan selected regimes source row).snd = false := by
  change decide (∃ target : LayerCurrentSourceTargets plan selected regimes source,
    ¬ LayerCurrentSourcePhysical plan selected regimes source target ∧ row target) = false
  apply decide_eq_false
  rintro ⟨target, _⟩
  exact layer_refined_production_blocked_source_target plan selected regimes source notPrevious notOlder target

theorem layer_refined_production_full_source_shot_sum (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    (frees.elements.map (fun source =>
      bitValue (layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source)).snd)).sum =
      (layerRefinedPopulationObservationAdd
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).fst)
        (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value
          (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).snd)).snd := by
  let weight := fun source => bitValue
    (layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source)).snd
  have previous := weighted_subtype_sum frees (LayerRefinedProductionCohortSource plan .previous) weight
  have older := weighted_subtype_sum frees (LayerRefinedProductionCohortSource plan .older) weight
  change (frees.elements.map weight).sum =
    ((subtypeListing frees (LayerRefinedProductionCohortSource plan .previous)).elements.map (fun source => weight source.val)).sum +
    ((subtypeListing frees (LayerRefinedProductionCohortSource plan .older)).elements.map (fun source => weight source.val)).sum
  rw [previous, older, ← sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  by_cases isPrevious : LayerRefinedProductionCohortSource plan .previous source
  · have notOlder : ¬ LayerRefinedProductionCohortSource plan .older source :=
      fun isOlder => layer_refined_production_cohort_sources_disjoint plan source isOlder isPrevious
    simp [isPrevious, notOlder]
  · by_cases isOlder : LayerRefinedProductionCohortSource plan .older source
    · simp [isPrevious, isOlder]
    · have zero : weight source = 0 := by
        change bitValue (layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source)).snd = 0
        rw [layer_refined_production_blocked_source_shot cones frees plan selected.val regimes
          source isPrevious isOlder (rows source)]
        rfl
      simp [isPrevious, isOlder, zero]

theorem layer_refined_production_source_rows_return_indegree (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (value : LayerTrackedValues F) (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    layerTrackedReturnIndegree frees
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes value rows) =
      layerTrackedReturnIndegree frees value +
        (layerRefinedPopulationObservationAdd
          (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .previous value
            (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).fst)
          (layerRefinedProductionActualCohortRowsObservation cones frees plan selected.val regimes .older value
            (layerRefinedProductionFullRowsToCohorts plan selected.val regimes rows).snd)).snd := by
  change (frees.elements.map (fun source => value.returnShots source +
    bitValue (layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source)).snd)).sum = _
  rw [sum_map_add_weights, layer_refined_production_full_source_shot_sum]
  rfl

end ReducibleFlow.Formal


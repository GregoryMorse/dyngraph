module
public import LayerRefinedProductionRelevantSourceCounts
public import LayerRefinedKeyOffsets

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F G : Type}

open Classical

theorem layer_refined_production_equal_cache_phase (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue)) :
    second.depth = 0 ↔ first.depth = 0 :=
  (layer_refined_production_prefix_first_projection secondFrees second secondValue secondIdle cache
    secondRep secondOccupied).symm.trans
      (layer_refined_production_prefix_first_projection firstFrees first firstValue firstIdle cache
        firstRep firstOccupied)

theorem layer_refined_production_equal_cache_cone_cohorts
    (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (cone : C) :
    layerPlacementCohort second (.inl cone) = layerPlacementCohort first (.inl cone) := by
  have previous := (secondRep.previousCones cone).symm.trans (firstRep.previousCones cone)
  have older := (secondRep.olderCones cone).symm.trans (firstRep.olderCones cone)
  cases firstCohort : layerPlacementCohort first (.inl cone) <;>
    cases secondCohort : layerPlacementCohort second (.inl cone) <;> simp_all

/-- Constructed whole-tag label matching. Only a finite label order is
chosen; no graph, future count or representative continuation is chosen.
The return-status quotient is retained, and normalized direct counters
are matched separately from exact degrees and return-shot counts. -/
noncomputable def layerRefinedProductionPrefixLabels (firstFrees : FiniteListing F) (secondFrees : FiniteListing G)
    (first : LayerPrefixPlan C F) (second : LayerPrefixPlan C G)
    (firstValue : LayerTrackedValues F) (secondValue : LayerTrackedValues G)
    (firstIdle : LayerIdleSourceCounterInvariant first firstValue)
    (secondIdle : LayerIdleSourceCounterInvariant second secondValue)
    (cache : LayerRefinedProductionCacheData C)
    (firstRep : LayerRefinedProductionPrefixRep firstFrees first firstValue cache)
    (secondRep : LayerRefinedProductionPrefixRep secondFrees second secondValue cache)
    (firstOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan firstFrees first firstValue))
    (secondOccupied : LayerPlainCountOccupied (layerPlainCountStateOfPlan secondFrees second secondValue))
    (firstReturns : LayerReturnCounterInvariant first firstValue)
    (secondReturns : LayerReturnCounterInvariant second secondValue)
    (focus : ∀ cone, second.focus cone = first.focus cone) :
    {labels : LabelIso F G // LayerRelevantStateMatch labels first second ∧
      LayerTrackedValuesMatch labels (layerRelativeRefinedValue firstValue) (layerRelativeRefinedValue secondValue)} := by
  let colored := equalColorSizeLabels firstFrees secondFrees
    (layerRefinedProductionRelevantSourceTag first firstValue)
    (layerRefinedProductionRelevantSourceTag second secondValue)
    (fun target => (layer_refined_production_prefix_relevant_population firstFrees first firstValue firstIdle
      cache firstRep target).trans
        (layer_refined_production_prefix_relevant_population secondFrees second secondValue secondIdle
          cache secondRep target).symm)
  have tags : ∀ source, layerRefinedProductionRelevantSourceTag second secondValue (colored.val.forward source) =
      layerRefinedProductionRelevantSourceTag first firstValue source := colored.property
  have markers : ∀ source, decide (second.ret = some (colored.val.forward source)) =
      decide (first.ret = some source) := by
    intro source
    simpa only [layer_refined_production_relevant_source_marker] using
      congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.fst.snd) (tags source)
  have cohorts := layer_refined_production_equal_cache_cone_cohorts firstFrees secondFrees first second
    firstValue secondValue cache firstRep secondRep
  have initial := layer_refined_production_equal_cache_phase firstFrees secondFrees first second
    firstValue secondValue firstIdle secondIdle cache firstRep secondRep firstOccupied secondOccupied
  refine ⟨colored.val, ?_, ?_⟩
  · refine ⟨focus, cohorts, ?_, ?_, ?_, initial⟩
    · intro source physical
      have firstTagged :
          layerRefinedProductionRelevantSourceTag first firstValue source =
          ((layerPlacementCohort first (.inr source), false), layerRefinedProductionTrackedSourceTag firstValue source) :=
        (layer_refined_production_relevant_physical_tag first firstValue _ _ source).mpr ⟨⟨physical, rfl⟩, rfl⟩
      have secondTagged := (tags source).trans firstTagged
      exact ((layer_refined_production_relevant_physical_tag second secondValue _ _
        (colored.val.forward source)).mp secondTagged).1.2
    · intro source
      have iffNamed := Iff.of_eq (congrArg (fun bit : Bool => bit = true) (markers source))
      simpa only [decide_eq_true_eq] using iffNamed
    · intro source _
      have sameCohort := congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.fst.fst) (tags source)
      have sameUnplaced :
          (layerRefinedProductionRelevantSourceTag second secondValue (colored.val.forward source)).fst.fst = .unplaced ↔
          (layerRefinedProductionRelevantSourceTag first firstValue source).fst.fst = .unplaced := by
        rw [sameCohort]
      exact (layer_refined_production_relevant_source_unplaced second secondValue (colored.val.forward source)).symm.trans
        (sameUnplaced.trans (layer_refined_production_relevant_source_unplaced first firstValue source))
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · intro source
      exact congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.snd.fst) (tags source)
    · intro source
      exact layer_small_count_positive_bit_injective _ _
        (secondReturns.shots (colored.val.forward source)).1 (firstReturns.shots source).1
        (congrArg (fun tag : LayerRefinedProductionRelevantTag => tag.snd.snd) (tags source))

end ReducibleFlow.Formal



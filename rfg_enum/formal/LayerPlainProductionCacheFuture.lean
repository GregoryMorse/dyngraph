module
public import LayerPlainProductionCacheData
public import LayerRelevantPlainFutures

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

open Classical

/-- Finite fiber matching is used only in this proof bridge. The cache
data and their reduced populations are computed arithmetically. -/
noncomputable def layerPlainReducedStateLabels (first second : LayerPlainCountState C)
    (focus : ∀ c, second.focus c = first.focus c)
    (cones : ∀ c, layerPlainCountConeCohort second c = layerPlainCountConeCohort first c)
    (initial : second.depth = 0 ↔ first.depth = 0)
    (sizes : ∀ tag, layerPlainReducedPopulation first tag = layerPlainReducedPopulation second tag) :
    {labels : LabelIso (LayerPlainCountFree first) (LayerPlainCountFree second) //
      LayerRelevantStateMatch labels (layerPlainCountPlan first) (layerPlainCountPlan second) ∧
        LayerPlainValuesMatch (layerPlainCountFreeListing first) (layerPlainCountFreeListing second) labels
          (layerPlainCountValues first) (layerPlainCountValues second)} := by
  let colored := equalColorSizeLabels (layerPlainCountFreeListing first) (layerPlainCountFreeListing second)
    (layerPlainRelevantFreeTag first) (layerPlainRelevantFreeTag second) (fun tag =>
      (layer_plain_relevant_fiber_population first tag).trans
        ((sizes tag).trans (layer_plain_relevant_fiber_population second tag).symm))
  have tags : ∀ f, layerPlainRelevantTag (layerPlainCountFreeTag second (colored.val.forward f)) =
      layerPlainRelevantTag (layerPlainCountFreeTag first f) := colored.property
  have markers : ∀ f, (layerPlainCountFreeTag second (colored.val.forward f)).fst.snd =
      (layerPlainCountFreeTag first f).fst.snd := by
    intro f
    have marked := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.snd) (tags f)
    simpa only [layer_plain_relevant_tag_marker] using marked
  refine ⟨colored.val, ?_, ?_⟩
  · refine ⟨focus, cones, ?_, ?_, ?_, initial⟩
    · intro f physical
      have firstPhysical : (layerPlainCountFreeTag first f).fst.snd = false := by
        cases marked : (layerPlainCountFreeTag first f).fst.snd with
        | false => rfl
        | true => exact False.elim (physical ((layer_plain_count_free_return first f).mpr marked))
      have secondPhysical := (markers f).trans firstPhysical
      have carried := tags f
      rw [layer_plain_relevant_tag_physical _ secondPhysical,
        layer_plain_relevant_tag_physical _ firstPhysical] at carried
      rw [layer_plain_count_free_cohort second (colored.val.forward f), layer_plain_count_free_cohort first f]
      exact congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) carried
    · intro f
      rw [layer_plain_count_free_return second (colored.val.forward f), layer_plain_count_free_return first f, markers f]
    · intro f _
      have cohort := congrArg (fun tag : LayerPlainMergedSourceTag => tag.fst.fst) (tags f)
      have collapsed : (layerPlainRelevantTag (layerPlainCountFreeTag second (colored.val.forward f))).fst.fst = .unplaced ↔
          (layerPlainRelevantTag (layerPlainCountFreeTag first f)).fst.fst = .unplaced := by
        rw [cohort]
      have raw := (layer_plain_relevant_tag_unplaced (layerPlainCountFreeTag second (colored.val.forward f))).symm.trans
        (collapsed.trans (layer_plain_relevant_tag_unplaced (layerPlainCountFreeTag first f)))
      rw [← layer_placement_cohort_unplaced (layerPlainCountPlan second) (.inr (colored.val.forward f)),
        layer_plain_count_free_cohort second (colored.val.forward f),
        ← layer_placement_cohort_unplaced (layerPlainCountPlan first) (.inr f), layer_plain_count_free_cohort first f]
      exact raw
  · refine { direct := rfl, returnDirect := rfl, returnIndegree := ?_, positive := ?_ }
    · change ((layerPlainCountFreeListing second).elements.map (fun _ => (0 : Nat))).sum =
        ((layerPlainCountFreeListing first).elements.map (fun _ => (0 : Nat))).sum
      rw [sum_map_zero_weights, sum_map_zero_weights]
    · intro f
      rw [layer_plain_count_free_positive second (colored.val.forward f), layer_plain_count_free_positive first f]
      have bit := congrArg Prod.snd (tags f)
      simpa only [layer_plain_relevant_tag_positive] using bit

noncomputable def layerPlainProductionCacheLabels (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (focus : ∀ c, second.focus c = first.focus c)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second) :
    {labels : LabelIso (LayerPlainCountFree first) (LayerPlainCountFree second) //
      LayerRelevantStateMatch labels (layerPlainCountPlan first) (layerPlainCountPlan second) ∧
        LayerPlainValuesMatch (layerPlainCountFreeListing first) (layerPlainCountFreeListing second) labels
          (layerPlainCountValues first) (layerPlainCountValues second)} :=
  layerPlainReducedStateLabels first second focus
    (fun c => (congrFun (layer_plain_production_cache_cone_cohorts first second same) c).symm)
    (layer_plain_production_cache_phase first second firstGuard secondGuard firstOccupied secondOccupied same)
    (layer_plain_production_cache_reduced_populations first second firstGuard secondGuard same)

/-- The six-component cache is sufficient for every plain keyed future.
Both source-label matching and the return-cohort quotient are derived,
not supplied as future-count invariance assumptions. -/
theorem layer_plain_production_cache_future (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (focus : ∀ c, second.focus c = first.focus c)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second)
    (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing first) layers
      (layerPlainCountPlan first) (layerPlainCountValues first) key =
    layerFuturePlainTable cones (layerPlainCountFreeListing second) layers
      (layerPlainCountPlan second) (layerPlainCountValues second) key := by
  let labels := layerPlainProductionCacheLabels first second firstGuard secondGuard firstOccupied secondOccupied focus same
  exact layer_relevant_plain_future_table cones _ _ labels.val layers _ _ labels.property.1 _ _ labels.property.2 key

theorem layer_plain_production_cache_complete_evaluation (cones : FiniteListing C)
    (first second : LayerPlainCountState C)
    (firstGuard : LayerNumericPlainPopulationGuard first.populations)
    (secondGuard : LayerNumericPlainPopulationGuard second.populations)
    (firstOccupied : LayerPlainCountOccupied first) (secondOccupied : LayerPlainCountOccupied second)
    (focus : ∀ c, second.focus c = first.focus c)
    (same : layerPlainProductionCacheData first = layerPlainProductionCacheData second)
    (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing first)
      (layerPlainCountPlan first) (layerPlainCountValues first) key =
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing second)
      (layerPlainCountPlan second) (layerPlainCountValues second) key := by
  let labels := layerPlainProductionCacheLabels first second firstGuard secondGuard firstOccupied secondOccupied focus same
  exact layer_relevant_plain_complete_evaluation cones _ _ labels.val _ _ labels.property.1 _ _ labels.property.2 key

end ReducibleFlow.Formal


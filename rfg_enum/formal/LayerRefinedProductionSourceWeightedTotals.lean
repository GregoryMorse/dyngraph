module
public import LayerRefinedProductionSourceClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {F : Type u}

open Classical

theorem layer_refined_production_class_source_weighted_sum
    (classes : LayerRefinedProductionClasses) (weight : Nat × Bool → Nat) :
    ((layerRefinedProductionClassSourceListing classes).elements.map
      (fun source => weight (layerRefinedProductionClassSourceTag classes source))).sum =
        layerRefinedProductionClassWeightedTotal classes weight := by
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    simp only [layerRefinedProductionClassSourceListing, sumListing,
      List.map_append, List.map_map, Function.comp_def, List.sum_append]
    change ((finListing head.snd).elements.map (fun _ => weight head.fst)).sum +
      ((layerRefinedProductionClassSourceListing tail).elements.map
        (fun source => weight (layerRefinedProductionClassSourceTag tail source))).sum = _
    rw [sum_map_constant, fin_listing_length, ih]
    rfl

/-- Class-weighted conservation now applies to actual source labels,
not only to their canonical dictionary representation. -/
theorem layer_refined_production_actual_source_weighted_sum (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) (weight : Nat × Bool → Nat) :
    (frees.elements.map (fun source => weight (tag source))).sum =
      layerRefinedProductionClassWeightedTotal classes weight := by
  let labels := layerRefinedProductionSourceLabels frees tag classes counts
  have reindexed := weighted_sum_relabel frees (layerRefinedProductionClassSourceListing classes)
    labels.val (fun source => weight (tag source))
    (fun source => weight (layerRefinedProductionClassSourceTag classes source))
    (fun source => congrArg weight (labels.property source).symm)
  exact reindexed.trans (layer_refined_production_class_source_weighted_sum classes weight)

theorem layer_refined_production_actual_source_shot_flags (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) :
    (frees.elements.map (fun source => bitValue (tag source).snd)).sum =
      layerRefinedProductionClassShots classes :=
  (layer_refined_production_actual_source_weighted_sum frees tag classes counts
    (fun output => bitValue output.snd)).trans (layer_refined_production_class_shots_as_weighted classes)

theorem layer_refined_production_tracked_shot_flag_exact (value : LayerTrackedValues F)
    (source : F) (oneShot : value.returnShots source ≤ 1) :
    bitValue (layerRefinedProductionTrackedSourceTag value source).snd = value.returnShots source := by
  have alternatives : value.returnShots source = 0 ∨ value.returnShots source = 1 := by omega
  rcases alternatives with zero | one
  · simp [layerRefinedProductionTrackedSourceTag, zero, bitValue]
  · simp [layerRefinedProductionTrackedSourceTag, one, bitValue]

/-- One-shot guards recover the exact indegree contribution from flags;
merely remembering nonzero flags would not suffice without this bound. -/
theorem layer_refined_production_actual_source_stored_shots (frees : FiniteListing F)
    (value : LayerTrackedValues F) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees (layerRefinedProductionTrackedSourceTag value) classes)
    (oneShot : ∀ source, value.returnShots source ≤ 1) :
    layerTrackedReturnIndegree frees value = layerRefinedProductionClassShots classes := by
  have pointwise := congrArg List.sum (List.map_congr_left
    (l := frees.elements) (fun source _ =>
      (layer_refined_production_tracked_shot_flag_exact value source (oneShot source)).symm))
  exact pointwise.trans (layer_refined_production_actual_source_shot_flags frees
    (layerRefinedProductionTrackedSourceTag value) classes counts)

theorem layer_refined_production_actual_source_plain_counts (frees : FiniteListing F)
    (tag : F → Nat × Bool) (classes : LayerRefinedProductionClasses)
    (counts : LayerRefinedProductionSourceCounts frees tag classes) (positive : Bool) :
    selectionSize frees.elements (fun source => ((tag source).fst != 0) = positive) =
      layerRefinedProductionPlainCounts classes positive := by
  have weighted := layer_refined_production_actual_source_weighted_sum frees tag classes counts
    (fun output => if (output.fst != 0) = positive then 1 else 0)
  refine Eq.trans ?_ weighted
  unfold selectionSize
  rw [boolean_marked_filter_length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  by_cases selected : ((tag source).fst != 0) = positive <;> simp [selected]

end ReducibleFlow.Formal


module
public import LayerRefinedProductionCanonicalTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerRefinedProductionClassWeightedTotal (classes : LayerRefinedProductionClasses)
    (weight : Nat × Bool → Nat) : Nat :=
  (classes.map (fun entry => entry.snd * weight entry.fst)).sum

/-- Every bounded class-weighted total is determined by the histogram.
The class list may have repeated tags or zero-count entries. -/
theorem layer_refined_production_class_weighted_histogram_sum
    (cap : Nat) (classes : LayerRefinedProductionClasses)
    (bounded : LayerRefinedProductionClassesBounded classes cap) (weight : Nat × Bool → Nat) :
    layerRefinedProductionClassWeightedTotal classes weight =
      ((layerEscapeClassListing cap).elements.map (fun tag =>
        layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag) *
          weight (layerEscapeTagBefore tag))).sum := by
  induction classes with
  | nil =>
    simp only [layerRefinedProductionClassWeightedTotal, layerRefinedProductionClassHistogram,
      List.map_nil, List.sum_nil, Nat.zero_mul, sum_map_zero_weights]
  | cons head tail ih =>
    have headBound := bounded head List.mem_cons_self
    have tailBound : LayerRefinedProductionClassesBounded tail cap := fun entry member =>
      bounded entry (List.mem_cons.mpr (Or.inr member))
    let chosen : LayerEscapeClass cap := (⟨head.fst.fst, Nat.lt_succ_of_le headBound⟩, head.fst.snd)
    have chosenOutput : layerEscapeTagBefore chosen = head.fst := rfl
    have first : ∀ tag : LayerEscapeClass cap,
        (if head.fst = layerEscapeTagBefore tag then head.snd else 0) *
            weight (layerEscapeTagBefore tag) =
        if tag = chosen then head.snd * weight head.fst else 0 := by
      intro tag
      by_cases same : tag = chosen
      · rw [same, chosenOutput, if_pos rfl, if_pos rfl]
      · have different : head.fst ≠ layerEscapeTagBefore tag := fun equal =>
          same (layer_refined_escape_tag_injective tag chosen (equal.symm.trans chosenOutput.symm))
        rw [if_neg different, if_neg same, Nat.zero_mul]
    have terms : ∀ tag : LayerEscapeClass cap,
        layerRefinedProductionClassHistogram (head :: tail) (layerEscapeTagBefore tag) *
          weight (layerEscapeTagBefore tag) =
        (if tag = chosen then head.snd * weight head.fst else 0) +
          layerRefinedProductionClassHistogram tail (layerEscapeTagBefore tag) *
            weight (layerEscapeTagBefore tag) := by
      intro tag
      change ((if head.fst = layerEscapeTagBefore tag then head.snd else 0) +
        layerRefinedProductionClassHistogram tail (layerEscapeTagBefore tag)) *
          weight (layerEscapeTagBefore tag) = _
      rw [Nat.add_mul, first tag]
    have split := congrArg List.sum (List.map_congr_left
      (l := (layerEscapeClassListing cap).elements) (fun tag _ => terms tag))
    rw [sum_map_add_weights, sum_map_single_weight (layerEscapeClassListing cap).nodup chosen
      ((layerEscapeClassListing cap).complete chosen)] at split
    change head.snd * weight head.fst + layerRefinedProductionClassWeightedTotal tail weight = _
    rw [split, ih tailBound]

theorem layer_refined_production_canonical_bound (cap : Nat)
    (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesBounded (layerRefinedProductionCanonicalClasses cap classes) cap := by
  intro entry member
  have original := (List.mem_filter.mp member).1
  exact layer_refined_production_raw_canonical_bound cap classes entry original

theorem layer_refined_production_canonical_weighted_total (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (weight : Nat × Bool → Nat) :
    layerRefinedProductionClassWeightedTotal (layerRefinedProductionCanonicalClasses cap classes) weight =
      layerRefinedProductionClassWeightedTotal classes weight := by
  rw [layer_refined_production_class_weighted_histogram_sum cap _
    (layer_refined_production_canonical_bound cap classes),
    layer_refined_production_canonical_histogram cap classes bounded,
    ← layer_refined_production_class_weighted_histogram_sum cap classes bounded]

theorem layer_refined_production_class_total_as_weighted (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassWeightedTotal classes (fun _ => 1) =
      layerRefinedProductionClassTotal classes := by
  simp only [layerRefinedProductionClassWeightedTotal, layerRefinedProductionClassTotal, Nat.mul_one]

theorem layer_refined_production_class_shots_as_weighted (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassWeightedTotal classes (fun tag => bitValue tag.snd) =
      layerRefinedProductionClassShots classes := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  exact Nat.mul_comm _ _

theorem layer_refined_production_canonical_total (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    layerRefinedProductionClassTotal (layerRefinedProductionCanonicalClasses cap classes) =
      layerRefinedProductionClassTotal classes := by
  have counted := layer_refined_production_canonical_weighted_total cap classes bounded (fun _ => 1)
  rw [layer_refined_production_class_total_as_weighted,
    layer_refined_production_class_total_as_weighted] at counted
  exact counted

theorem layer_refined_production_canonical_shots (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    layerRefinedProductionClassShots (layerRefinedProductionCanonicalClasses cap classes) =
      layerRefinedProductionClassShots classes := by
  have counted := layer_refined_production_canonical_weighted_total cap classes bounded (fun tag => bitValue tag.snd)
  rw [layer_refined_production_class_shots_as_weighted,
    layer_refined_production_class_shots_as_weighted] at counted
  exact counted

theorem layer_refined_production_canonicalize_total (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassTotal (layerRefinedProductionCanonicalizeClasses classes) =
      layerRefinedProductionClassTotal classes :=
  layer_refined_production_canonical_total _ classes (layer_refined_production_class_degree_cap_bound classes)

theorem layer_refined_production_canonicalize_shots (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassShots (layerRefinedProductionCanonicalizeClasses classes) =
      layerRefinedProductionClassShots classes :=
  layer_refined_production_canonical_shots _ classes (layer_refined_production_class_degree_cap_bound classes)

end ReducibleFlow.Formal


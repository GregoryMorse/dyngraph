module
public import LayerRefinedProductionBothClassesLiteral

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def LayerRefinedProductionClassesBounded (classes : LayerRefinedProductionClasses) (cap : Nat) : Prop :=
  ∀ entry, entry ∈ classes → entry.fst.fst ≤ cap

def layerRefinedProductionClassDegreeCap (classes : LayerRefinedProductionClasses) : Nat :=
  listNatMaximum (classes.map (fun entry => entry.fst.fst))

theorem layer_refined_production_class_degree_cap_bound (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesBounded classes (layerRefinedProductionClassDegreeCap classes) := by
  intro entry member
  exact list_nat_maximum_member (List.mem_map.mpr ⟨entry, member, rfl⟩)

def layerRefinedProductionDropZeroClasses (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  classes.filter (fun entry => entry.snd != 0)

theorem layer_refined_production_drop_zero_histogram (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassHistogram (layerRefinedProductionDropZeroClasses classes) =
      layerRefinedProductionClassHistogram classes := by
  funext output
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    by_cases zero : head.snd = 0
    · simp [layerRefinedProductionDropZeroClasses, layerRefinedProductionClassHistogram,
        zero] at ih ⊢
      exact ih
    · simp [layerRefinedProductionDropZeroClasses, layerRefinedProductionClassHistogram,
        zero] at ih ⊢
      rw [ih]

theorem layer_refined_escape_tag_injective {cap : Nat} (first second : LayerEscapeClass cap)
    (same : layerEscapeTagBefore first = layerEscapeTagBefore second) : first = second := by
  have degree := congrArg Prod.fst same
  have shot := congrArg Prod.snd same
  exact Prod.ext (Fin.ext degree) shot

def layerRefinedProductionRawCanonicalClasses (cap : Nat) (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  (layerEscapeClassListing cap).elements.map (fun tag =>
    (layerEscapeTagBefore tag, layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag)))

theorem layer_refined_production_raw_canonical_at_bounded_output
    (cap : Nat) (classes : LayerRefinedProductionClasses) (output : Nat × Bool)
    (within : output.fst ≤ cap) :
    layerRefinedProductionClassHistogram (layerRefinedProductionRawCanonicalClasses cap classes) output =
      layerRefinedProductionClassHistogram classes output := by
  let chosen : LayerEscapeClass cap := (⟨output.fst, Nat.lt_succ_of_le within⟩, output.snd)
  have chosenOutput : layerEscapeTagBefore chosen = output := rfl
  unfold layerRefinedProductionClassHistogram layerRefinedProductionRawCanonicalClasses
  rw [List.map_map]
  change ((layerEscapeClassListing cap).elements.map (fun tag =>
    if layerEscapeTagBefore tag = output then
      layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag) else 0)).sum = _
  have terms : ∀ tag : LayerEscapeClass cap,
      (if layerEscapeTagBefore tag = output then
        layerRefinedProductionClassHistogram classes (layerEscapeTagBefore tag) else 0) =
      if tag = chosen then layerRefinedProductionClassHistogram classes output else 0 := by
    intro tag
    by_cases same : tag = chosen
    · rw [same, chosenOutput, if_pos rfl, if_pos rfl]
    · have different : layerEscapeTagBefore tag ≠ output := fun equal =>
        same (layer_refined_escape_tag_injective tag chosen (equal.trans chosenOutput.symm))
      rw [if_neg different, if_neg same]
  rw [funext terms]
  exact sum_map_single_weight (layerEscapeClassListing cap).nodup chosen
    ((layerEscapeClassListing cap).complete chosen) _

theorem layer_refined_production_histogram_above_bound (classes : LayerRefinedProductionClasses)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (output : Nat × Bool) (outside : cap < output.fst) :
    layerRefinedProductionClassHistogram classes output = 0 := by
  unfold layerRefinedProductionClassHistogram
  have terms : ∀ entry, entry ∈ classes →
      (if entry.fst = output then entry.snd else 0) = 0 := by
    intro entry member
    have bound := bounded entry member
    have different : entry.fst ≠ output := by
      intro same
      rw [same] at bound
      omega
    rw [if_neg different]
  exact (congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_weights classes)

theorem layer_refined_production_raw_canonical_bound (cap : Nat)
    (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClassesBounded (layerRefinedProductionRawCanonicalClasses cap classes) cap := by
  intro entry member
  obtain ⟨tag, _, equal⟩ := List.mem_map.mp member
  subst entry
  exact Nat.le_of_lt_succ tag.fst.isLt

theorem layer_refined_production_raw_canonical_histogram (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    layerRefinedProductionClassHistogram (layerRefinedProductionRawCanonicalClasses cap classes) =
      layerRefinedProductionClassHistogram classes := by
  funext output
  by_cases within : output.fst ≤ cap
  · exact layer_refined_production_raw_canonical_at_bounded_output cap classes output within
  · have outside : cap < output.fst := by omega
    rw [layer_refined_production_histogram_above_bound _ cap
      (layer_refined_production_raw_canonical_bound cap classes) output outside,
      layer_refined_production_histogram_above_bound classes cap bounded output outside]

/-- Degrees are enumerated only through a bound proved from the input,
and every zero-count tag is removed from the concrete dictionary key. -/
def layerRefinedProductionCanonicalClasses (cap : Nat)
    (classes : LayerRefinedProductionClasses) : LayerRefinedProductionClasses :=
  layerRefinedProductionDropZeroClasses (layerRefinedProductionRawCanonicalClasses cap classes)

theorem layer_refined_production_canonical_histogram (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    layerRefinedProductionClassHistogram (layerRefinedProductionCanonicalClasses cap classes) =
      layerRefinedProductionClassHistogram classes :=
  (layer_refined_production_drop_zero_histogram _).trans
    (layer_refined_production_raw_canonical_histogram cap classes bounded)

theorem layer_refined_production_canonical_equal_at_same_bound (cap : Nat)
    (first second : LayerRefinedProductionClasses)
    (same : layerRefinedProductionClassHistogram first = layerRefinedProductionClassHistogram second) :
    layerRefinedProductionCanonicalClasses cap first = layerRefinedProductionCanonicalClasses cap second := by
  unfold layerRefinedProductionCanonicalClasses layerRefinedProductionRawCanonicalClasses
  rw [same]

def layerRefinedProductionCanonicalizeClasses (classes : LayerRefinedProductionClasses) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionCanonicalClasses (layerRefinedProductionClassDegreeCap classes) classes

theorem layer_refined_production_canonicalize_histogram (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionClassHistogram (layerRefinedProductionCanonicalizeClasses classes) =
      layerRefinedProductionClassHistogram classes :=
  layer_refined_production_canonical_histogram _ classes
    (layer_refined_production_class_degree_cap_bound classes)

end ReducibleFlow.Formal


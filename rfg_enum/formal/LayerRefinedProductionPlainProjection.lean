module
public import LayerRefinedProductionClassReturnSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The plain projection forgets exact degree and return-shot flags,
but counts every physical source exactly once. -/
def layerRefinedProductionPlainCounts (classes : LayerRefinedProductionClasses)
    (positive : Bool) : Nat :=
  layerRefinedProductionClassWeightedTotal classes
    (fun tag => if (tag.fst != 0) = positive then 1 else 0)

theorem layer_refined_production_plain_counts_total
    (classes : LayerRefinedProductionClasses) :
    layerRefinedProductionPlainCounts classes false +
      layerRefinedProductionPlainCounts classes true = layerRefinedProductionClassTotal classes := by
  unfold layerRefinedProductionPlainCounts layerRefinedProductionClassWeightedTotal
  rw [← sum_map_add_weights]
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry _
  cases positive : (entry.fst.fst != 0) <;> simp [positive]

theorem layer_refined_production_plain_counts_append
    (first second : LayerRefinedProductionClasses) (positive : Bool) :
    layerRefinedProductionPlainCounts (first ++ second) positive =
      layerRefinedProductionPlainCounts first positive +
        layerRefinedProductionPlainCounts second positive := by
  simp only [layerRefinedProductionPlainCounts, layerRefinedProductionClassWeightedTotal,
    List.map_append, List.sum_append]

theorem layer_refined_production_canonical_plain_counts (cap : Nat)
    (classes : LayerRefinedProductionClasses)
    (bounded : LayerRefinedProductionClassesBounded classes cap) (positive : Bool) :
    layerRefinedProductionPlainCounts (layerRefinedProductionCanonicalClasses cap classes) positive =
      layerRefinedProductionPlainCounts classes positive :=
  layer_refined_production_canonical_weighted_total cap classes bounded _

theorem layer_refined_production_canonicalize_plain_counts
    (classes : LayerRefinedProductionClasses) (positive : Bool) :
    layerRefinedProductionPlainCounts (layerRefinedProductionCanonicalizeClasses classes) positive =
      layerRefinedProductionPlainCounts classes positive :=
  layer_refined_production_canonical_plain_counts _ classes
    (layer_refined_production_class_degree_cap_bound classes) positive

/-- Previous physical vertices have no outgoing degree or stored return
shot yet. A zero population is represented by the empty dictionary. -/
def layerRefinedProductionPreviousClasses (previous : Nat) : LayerRefinedProductionClasses :=
  if previous = 0 then [] else [((0, false), previous)]

theorem layer_refined_production_previous_total (previous : Nat) :
    layerRefinedProductionClassTotal (layerRefinedProductionPreviousClasses previous) = previous := by
  by_cases zero : previous = 0 <;>
    simp [layerRefinedProductionPreviousClasses, layerRefinedProductionClassTotal, zero]

theorem layer_refined_production_previous_shots (previous : Nat) :
    layerRefinedProductionClassShots (layerRefinedProductionPreviousClasses previous) = 0 := by
  by_cases zero : previous = 0 <;>
    simp [layerRefinedProductionPreviousClasses, layerRefinedProductionClassShots, bitValue, zero]

theorem layer_refined_production_previous_plain_counts (previous : Nat) (positive : Bool) :
    layerRefinedProductionPlainCounts (layerRefinedProductionPreviousClasses previous) positive =
      if positive then 0 else previous := by
  by_cases zero : previous = 0 <;> cases positive <;>
    simp [layerRefinedProductionPreviousClasses, layerRefinedProductionPlainCounts,
      layerRefinedProductionClassWeightedTotal, zero]

theorem layer_refined_production_previous_positive (previous : Nat) :
    LayerRefinedProductionClassesPositive (layerRefinedProductionPreviousClasses previous) := by
  intro entry member
  by_cases zero : previous = 0
  · simp [layerRefinedProductionPreviousClasses, zero] at member
  · have same : entry = ((0, false), previous) := by
      simpa [layerRefinedProductionPreviousClasses, zero] using member
    subst entry
    omega

theorem layer_refined_production_previous_unique (previous : Nat) :
    LayerRefinedProductionClassesUnique (layerRefinedProductionPreviousClasses previous) := by
  by_cases zero : previous = 0 <;>
    simp [LayerRefinedProductionClassesUnique, layerRefinedProductionPreviousClasses, zero]

theorem layer_refined_production_previous_bound (previous : Nat) :
    LayerRefinedProductionClassesBounded (layerRefinedProductionPreviousClasses previous) 0 := by
  intro entry member
  by_cases zero : previous = 0
  · simp [layerRefinedProductionPreviousClasses, zero] at member
  · have same : entry = ((0, false), previous) := by
      simpa [layerRefinedProductionPreviousClasses, zero] using member
    subst entry
    exact Nat.le_refl 0

theorem layer_refined_production_previous_return_support (previous returnStatus : Nat) :
    LayerRefinedProductionClassReturnSupport (layerRefinedProductionPreviousClasses previous) returnStatus := by
  intro entry member _ shot
  by_cases zero : previous = 0
  · simp [layerRefinedProductionPreviousClasses, zero] at member
  · have same : entry = ((0, false), previous) := by
      simpa [layerRefinedProductionPreviousClasses, zero] using member
    subst entry
    cases shot

end ReducibleFlow.Formal


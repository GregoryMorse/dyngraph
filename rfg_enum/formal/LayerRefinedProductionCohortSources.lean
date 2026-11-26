module
public import LayerRefinedProductionActualCacheTerminal
public import LayerCohortState
public import MarkedCoverMonopoly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def LayerRefinedProductionCohortSource (plan : LayerPrefixPlan C F)
    (cohort : LayerPlacementCohort) (source : F) : Prop :=
  plan.ret ≠ some source ∧ layerPlacementCohort plan (.inr source) = cohort

noncomputable def layerRefinedProductionCohortSourceListing (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (cohort : LayerPlacementCohort) :
    FiniteListing {source // LayerRefinedProductionCohortSource plan cohort source} :=
  subtypeListing frees (LayerRefinedProductionCohortSource plan cohort)

def LayerRefinedProductionPlacedSource (plan : LayerPrefixPlan C F) (source : F) : Prop :=
  plan.ret ≠ some source ∧ layerPlacementCohort plan (.inr source) ≠ .unplaced

noncomputable def layerRefinedProductionPlacedSourceListing (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) :
    FiniteListing {source // LayerRefinedProductionPlacedSource plan source} :=
  subtypeListing frees (LayerRefinedProductionPlacedSource plan)

theorem layer_refined_production_restricted_tag_count (frees : FiniteListing F)
    (P : F → Prop) (tag : F → Nat × Bool) (output : Nat × Bool) :
    selectionSize (subtypeListing frees P).elements (fun source => tag source.val = output) =
      selectionSize frees.elements (fun source => P source ∧ tag source = output) := by
  have count := contained_selection_size frees
    (S := P) (P := fun source => P source ∧ tag source = output) (fun _ hit => hit.1)
  have masks : subsetRestriction P (fun source => P source ∧ tag source = output) =
      (fun source : {source // P source} => tag source.val = output) := by
    funext source
    apply propext
    exact ⟨fun hit => hit.2, fun hit => ⟨source.property, hit⟩⟩
  rw [masks] at count
  exact count

theorem layer_refined_production_placed_cohort_split (plan : LayerPrefixPlan C F) (source : F) :
    LayerRefinedProductionPlacedSource plan source ↔
      LayerRefinedProductionCohortSource plan .previous source ∨
        LayerRefinedProductionCohortSource plan .older source := by
  unfold LayerRefinedProductionPlacedSource LayerRefinedProductionCohortSource
  cases layerPlacementCohort plan (.inr source) <;> simp

/-- The placed source population is the disjoint union of previous and
older physical sources. Neither unplaced sources nor the virtual return
are silently included in its class dictionary. -/
theorem layer_refined_production_placed_tag_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (tag : F → Nat × Bool) (output : Nat × Bool) :
    selectionSize (layerRefinedProductionPlacedSourceListing frees plan).elements
      (fun source => tag source.val = output) =
      selectionSize (layerRefinedProductionCohortSourceListing frees plan .previous).elements
        (fun source => tag source.val = output) +
      selectionSize (layerRefinedProductionCohortSourceListing frees plan .older).elements
        (fun source => tag source.val = output) := by
  have split := selection_size_test_partition frees.elements
    (fun source => LayerRefinedProductionPlacedSource plan source ∧ tag source = output)
    (fun source => layerPlacementCohort plan (.inr source) = .older)
  have first : (fun source => ¬ layerPlacementCohort plan (.inr source) = .older ∧
      (LayerRefinedProductionPlacedSource plan source ∧ tag source = output)) =
      (fun source => LayerRefinedProductionCohortSource plan .previous source ∧ tag source = output) := by
    funext source
    apply propext
    unfold LayerRefinedProductionPlacedSource LayerRefinedProductionCohortSource
    cases layerPlacementCohort plan (.inr source) <;> simp
  have second : (fun source => layerPlacementCohort plan (.inr source) = .older ∧
      (LayerRefinedProductionPlacedSource plan source ∧ tag source = output)) =
      (fun source => LayerRefinedProductionCohortSource plan .older source ∧ tag source = output) := by
    funext source
    apply propext
    unfold LayerRefinedProductionPlacedSource LayerRefinedProductionCohortSource
    cases layerPlacementCohort plan (.inr source) <;> simp
  rw [first, second] at split
  simpa only [layerRefinedProductionPlacedSourceListing,
    layerRefinedProductionCohortSourceListing, layer_refined_production_restricted_tag_count] using split

theorem layer_refined_production_previous_histogram (previous : Nat) (output : Nat × Bool) :
    layerRefinedProductionClassHistogram (layerRefinedProductionPreviousClasses previous) output =
      if (0, false) = output then previous else 0 := by
  by_cases zero : previous = 0 <;>
    simp [layerRefinedProductionPreviousClasses, layerRefinedProductionClassHistogram, zero]

theorem layer_refined_production_constant_source_counts (frees : FiniteListing F)
    (tag : F → Nat × Bool) (zero : ∀ source, tag source = (0, false)) :
    LayerRefinedProductionSourceCounts frees tag
      (layerRefinedProductionPreviousClasses frees.elements.length) := by
  intro output
  have masks : (fun source => tag source = output) = (fun _ => (0, false) = output) := by
    funext source
    rw [zero source]
  rw [masks, selection_size_constant_test, layer_refined_production_previous_histogram]
  by_cases hit : (0, false) = output <;> simp [hit]

theorem layer_refined_production_placed_source_counts (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (tag : F → Nat × Bool)
    (previous older : LayerRefinedProductionClasses)
    (previousCounts : LayerRefinedProductionSourceCounts
      (layerRefinedProductionCohortSourceListing frees plan .previous)
      (fun source => tag source.val) previous)
    (olderCounts : LayerRefinedProductionSourceCounts
      (layerRefinedProductionCohortSourceListing frees plan .older)
      (fun source => tag source.val) older) :
    LayerRefinedProductionSourceCounts (layerRefinedProductionPlacedSourceListing frees plan)
      (fun source => tag source.val) (previous ++ older) := by
  intro output
  rw [layer_refined_production_placed_tag_count, previousCounts output, olderCounts output]
  simp only [layerRefinedProductionClassHistogram, List.map_append, List.sum_append]

end ReducibleFlow.Formal


module
public import LayerRefinedProductionPrefixRepresentation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_prefix_no_unplaced (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (terminal : cache.unplacedPhysical = 0) :
    ∀ source, plan.ret ≠ some source →
      layerPlacementCohort plan (.inr source) ≠ .unplaced := by
  have zero : selectionSize frees.elements
      (LayerRefinedProductionCohortSource plan .unplaced) = 0 := by
    have counted := (selection_size_listing frees
      (LayerRefinedProductionCohortSource plan .unplaced)).symm
    exact counted.trans (rep.unplacedPhysical.symm.trans terminal)
  have absent := (selection_size_zero_iff_absent frees _).mp zero
  exact fun source physical unplaced => absent source ⟨physical, unplaced⟩

/-- Terminal depletion turns the placed-only dictionary into the
complete physical-source representation; the premise is discharged
from the literal prefix/cache relation rather than postulated. -/
theorem layer_refined_production_prefix_terminal_source_counts (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (terminal : cache.unplacedPhysical = 0) :
    LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value))
      (layerRefinedProductionCacheClasses cache) := by
  have placed := layer_refined_production_prefix_placed_counts frees plan value cache rep
  intro output
  have placedCount := placed output
  rw [layerRefinedProductionPlacedSourceListing,
    layer_refined_production_restricted_tag_count] at placedCount
  change selectionSize (subtypeListing frees (fun source => plan.ret ≠ some source)).elements
    (fun source => layerRefinedProductionTrackedSourceTag value source.val = output) = _
  rw [layer_refined_production_restricted_tag_count]
  have masks : (fun source => LayerRefinedProductionPlacedSource plan source ∧
      layerRefinedProductionTrackedSourceTag value source = output) =
      (fun source => plan.ret ≠ some source ∧
        layerRefinedProductionTrackedSourceTag value source = output) := by
    funext source
    apply propext
    exact ⟨fun hit => ⟨hit.1.1, hit.2⟩, fun hit => ⟨⟨hit.1,
      layer_refined_production_prefix_no_unplaced frees plan value cache rep terminal source hit.1⟩, hit.2⟩⟩
  rw [masks] at placedCount
  exact placedCount

theorem layer_refined_production_prefix_terminal_dictionary (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (terminal : cache.unplacedPhysical = 0)
    (observe : (Nat × Nat × Bool) → ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape => observe (0, 0, false)
      (layerTrackedRefinedHistogram frees value escape))).sum =
      weightedTableObservation (layerRefinedProductionCacheTerminalTable cache)
        (fun output => observe output.fst (fun tag => layerRefinedProductionClassHistogram output.snd tag +
          levelReturnHistogram plan.ret tag)) :=
  layer_refined_production_actual_cache_terminal_full_sum frees plan value idle cache
    (layer_refined_production_prefix_terminal_source_counts frees plan value cache rep terminal) observe

theorem layer_refined_production_prefix_terminal_relative_key (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (rep : LayerRefinedProductionPrefixRep frees plan value cache)
    (terminal : cache.unplacedPhysical = 0) :
    layerTrackedPlainKey frees (layerRelativeRefinedValue value) =
      layerRefinedRelativeQuery (layerRefinedProductionClassShots cache.olderPhysical) (0, 0, false) :=
  layer_refined_production_actual_cache_terminal_relative_key frees plan value idle returns cache
    (layer_refined_production_prefix_terminal_source_counts frees plan value cache rep terminal)

end ReducibleFlow.Formal



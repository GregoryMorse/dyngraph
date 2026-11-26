module
public import LayerRefinedProductionSourceWeightedTotals

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_refined_production_idle_virtual_zero (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan value) :
    ∀ source, plan.ret = some source → value.degree source = 0 ∧ value.returnShots source = 0 :=
  fun source marked => idle source (Or.inr marked)

theorem layer_refined_production_physical_return_indegree (frees : FiniteListing F)
    (ret : Option F) (value : LayerTrackedValues F)
    (virtualZero : ∀ source, ret = some source → value.returnShots source = 0) :
    layerTrackedReturnIndegree frees value =
      layerTrackedReturnIndegree (layerRefinedProductionPhysicalSourceListing frees ret)
        (layerRefinedProductionPhysicalValues ret value) := by
  have restricted := weighted_subtype_sum frees (fun source => ret ≠ some source) value.returnShots
  have terms := congrArg List.sum (List.map_congr_left
    (l := frees.elements) (fun source _ => show value.returnShots source =
      (if ret ≠ some source then value.returnShots source else 0) from by
        by_cases physical : ret ≠ some source
        · simp only [if_pos physical]
        · have marked : ret = some source := Classical.byContradiction physical
          simp only [if_neg physical, virtualZero source marked]))
  exact terms.trans restricted.symm

/-- Exact connection to the production cache terminal dictionary. The
source-count premise is the explicit whole physical representation
relation, independently constructible from the actual source data. -/
theorem layer_refined_production_actual_cache_terminal_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (counts : LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value))
      (layerRefinedProductionCacheClasses cache))
    (observe : (Nat × Nat × Bool) → ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape => observe (0, 0, false)
      (layerRefinedProductionPhysicalEscapeHistogram frees plan.ret value escape))).sum =
      weightedTableObservation (layerRefinedProductionCacheTerminalTable cache)
        (fun output => observe output.fst (layerRefinedProductionClassHistogram output.snd)) := by
  rw [layerRefinedProductionCacheTerminalTable, weighted_table_pushforward_observation]
  exact layer_refined_production_physical_escape_dictionary_sum frees plan.ret value
    (layer_refined_production_idle_virtual_zero plan value idle) _ counts _
    (layer_refined_production_class_degree_cap_bound _) (observe (0, 0, false))

theorem layer_refined_production_actual_cache_terminal_full_sum (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (cache : LayerRefinedProductionCacheData C)
    (counts : LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value))
      (layerRefinedProductionCacheClasses cache))
    (observe : (Nat × Nat × Bool) → ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape => observe (0, 0, false)
      (layerTrackedRefinedHistogram frees value escape))).sum =
      weightedTableObservation (layerRefinedProductionCacheTerminalTable cache)
        (fun output => observe output.fst (fun tag => layerRefinedProductionClassHistogram output.snd tag +
          levelReturnHistogram plan.ret tag)) := by
  rw [layerRefinedProductionCacheTerminalTable, weighted_table_pushforward_observation]
  exact layer_refined_production_full_escape_dictionary_sum frees plan.ret value
    (layer_refined_production_idle_virtual_zero plan value idle) _ counts _
    (layer_refined_production_class_degree_cap_bound _) (observe (0, 0, false))

theorem layer_refined_production_actual_cache_stored_shots (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (counts : LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value))
      (layerRefinedProductionCacheClasses cache)) :
    layerTrackedReturnIndegree frees value = layerRefinedProductionClassShots cache.olderPhysical := by
  have physical := layer_refined_production_physical_return_indegree frees plan.ret value
    (fun source marked => (idle source (Or.inr marked)).2)
  have classes := layer_refined_production_actual_source_stored_shots
    (layerRefinedProductionPhysicalSourceListing frees plan.ret) (layerRefinedProductionPhysicalValues plan.ret value)
    (layerRefinedProductionCacheClasses cache) counts (fun source => (returns.shots source.val).1)
  exact physical.trans (classes.trans (layer_refined_production_cache_classes_shots cache))

/-- The zero emitted terminal offset corresponds to the literal
normalized key only after adding the proved stored-shot total. -/
theorem layer_refined_production_actual_cache_terminal_relative_key (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (idle : LayerIdleSourceCounterInvariant plan value) (returns : LayerReturnCounterInvariant plan value)
    (cache : LayerRefinedProductionCacheData C)
    (counts : LayerRefinedProductionSourceCounts (layerRefinedProductionPhysicalSourceListing frees plan.ret)
      (layerRefinedProductionTrackedSourceTag (layerRefinedProductionPhysicalValues plan.ret value))
      (layerRefinedProductionCacheClasses cache)) :
    layerTrackedPlainKey frees (layerRelativeRefinedValue value) =
      layerRefinedRelativeQuery (layerRefinedProductionClassShots cache.olderPhysical) (0, 0, false) := by
  have shots := layer_refined_production_actual_cache_stored_shots frees plan value idle returns cache counts
  change (0, layerTrackedReturnIndegree frees value, false) =
    (0, layerRefinedProductionClassShots cache.olderPhysical + 0, false)
  rw [shots, Nat.add_zero]

end ReducibleFlow.Formal


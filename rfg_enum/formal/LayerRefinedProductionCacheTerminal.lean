module
public import LayerRefinedProductionEscapeLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

abbrev LayerRefinedProductionOutputKey := (Nat × Nat × Bool) × LayerRefinedProductionClasses

def layerRefinedProductionCacheTerminalDictionary (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable LayerRefinedProductionClasses :=
  layerRefinedProductionEscapeDictionary
    (layerRefinedProductionClassDegreeCap (layerRefinedProductionCacheClasses cache))
    (layerRefinedProductionCacheClasses cache)

/-- Terminal keys emit no new direct edge or return shot. Old stored
shots remain visible in the full physical histogram, not in the offset. -/
def layerRefinedProductionCacheTerminalTable (cache : LayerRefinedProductionCacheData C) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  weightedTablePushforward (fun histogram => ((0, 0, false), histogram))
    (layerRefinedProductionCacheTerminalDictionary cache)

theorem layer_refined_production_cache_terminal_literal_sum (cache : LayerRefinedProductionCacheData C)
    (observe : (Nat × Nat × Bool) → ((Nat × Bool) → Nat) → Int) :
    ((layerRefinedProductionEscapeAssignmentsListing (layerRefinedProductionCacheClasses cache)).elements.map
      (fun choices => observe (0, 0, false)
        (layerRefinedProductionEscapeAssignmentHistogram (layerRefinedProductionCacheClasses cache) choices))).sum =
      weightedTableObservation (layerRefinedProductionCacheTerminalTable cache)
        (fun output => observe output.fst (layerRefinedProductionClassHistogram output.snd)) := by
  rw [layerRefinedProductionCacheTerminalTable, weighted_table_pushforward_observation]
  exact layer_refined_production_escape_dictionary_literal_sum _ _
    (layer_refined_production_class_degree_cap_bound _) (observe (0, 0, false))

theorem layer_refined_production_cache_terminal_shape (cache : LayerRefinedProductionCacheData C) :
    WeightedTableKeyProperty (fun output => output.fst = (0, 0, false) ∧
      LayerRefinedProductionClassesPositive output.snd ∧
        LayerRefinedProductionClassesUnique output.snd ∧
          LayerRefinedProductionClassesBounded output.snd
            (layerRefinedProductionClassDegreeCap (layerRefinedProductionCacheClasses cache) + 1))
      (layerRefinedProductionCacheTerminalTable cache) := by
  apply weighted_table_pushforward_key_property
  intro entry member
  exact ⟨rfl, layer_refined_production_escape_dictionary_shape _ _ entry member⟩

theorem layer_refined_production_cache_terminal_population (cache : LayerRefinedProductionCacheData C)
    (terminal : LayerPlainProductionCacheTerminal (layerRefinedProductionCachePlain cache)) :
    WeightedTableKeyProperty (fun output =>
      layerRefinedProductionClassTotal output.snd = layerRefinedProductionCachePhysicalTotal cache ∧
        layerRefinedProductionClassShots output.snd = layerRefinedProductionClassShots cache.olderPhysical)
      (layerRefinedProductionCacheTerminalTable cache) := by
  apply weighted_table_pushforward_key_property
  intro entry member
  have conserved := layer_refined_production_escape_dictionary_conservation _ _
    (layer_refined_production_class_degree_cap_bound (layerRefinedProductionCacheClasses cache)) entry member
  have unplaced := terminal.2.1
  change cache.unplacedPhysical = 0 at unplaced
  rw [layer_refined_production_cache_classes_total,
    layer_refined_production_cache_classes_shots] at conserved
  simpa only [layerRefinedProductionCachePhysicalTotal, unplaced, Nat.add_zero] using conserved

/-- Refined terminal mass agrees with the already-proved plain engine,
including the zero-degree previous class and all stored return flags. -/
theorem layer_refined_production_cache_terminal_marginal (cache : LayerRefinedProductionCacheData C) :
    weightedTableObservation (layerRefinedProductionCacheTerminalTable cache) (fun _ => 1) =
      (layerPlainProductionCacheTerminalWeight (layerRefinedProductionCachePlain cache) : Int) := by
  rw [layerRefinedProductionCacheTerminalTable, weighted_table_pushforward_observation]
  have mass := layer_refined_production_escape_dictionary_marginal _ _
    (layer_refined_production_class_degree_cap_bound (layerRefinedProductionCacheClasses cache))
  rw [layerRefinedProductionCacheClasses, layer_refined_production_plain_counts_append,
    layer_refined_production_previous_plain_counts] at mass
  simpa only [if_true, Nat.zero_add, layerRefinedProductionCacheTerminalDictionary,
    layerPlainProductionCacheTerminalWeight, layerRefinedProductionCachePlain,
    layerRefinedProductionCacheClasses] using mass

end ReducibleFlow.Formal


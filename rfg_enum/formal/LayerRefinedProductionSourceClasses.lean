module
public import LayerRefinedProductionPhysicalEscapes

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {F : Type u}

open Classical

/-- Construct class-count data from actual labels. This is one data
entry per source, not an enumeration of edges, graphs or futures. -/
def layerRefinedProductionSourceEntries (frees : FiniteListing F) (tag : F → Nat × Bool) :
    LayerRefinedProductionClasses := frees.elements.map (fun source => (tag source, 1))

def layerRefinedProductionSourceClasses (frees : FiniteListing F) (tag : F → Nat × Bool) (cap : Nat) :
    LayerRefinedProductionClasses :=
  layerRefinedProductionCanonicalClasses cap (layerRefinedProductionSourceEntries frees tag)

theorem layer_refined_production_source_entries_counts (frees : FiniteListing F) (tag : F → Nat × Bool) :
    LayerRefinedProductionSourceCounts frees tag (layerRefinedProductionSourceEntries frees tag) := by
  intro output
  unfold selectionSize
  rw [boolean_marked_filter_length]
  simp only [layerRefinedProductionClassHistogram, layerRefinedProductionSourceEntries,
    List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  by_cases same : tag source = output <;> simp [same]

theorem layer_refined_production_source_entries_bound (frees : FiniteListing F) (tag : F → Nat × Bool)
    (cap : Nat) (bounded : ∀ source, (tag source).fst ≤ cap) :
    LayerRefinedProductionClassesBounded (layerRefinedProductionSourceEntries frees tag) cap := by
  intro entry member
  obtain ⟨source, _, same⟩ := List.mem_map.mp member
  subst entry
  exact bounded source

theorem layer_refined_production_source_counts_canonical (frees : FiniteListing F) (tag : F → Nat × Bool)
    (classes : LayerRefinedProductionClasses) (counts : LayerRefinedProductionSourceCounts frees tag classes)
    (cap : Nat) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    LayerRefinedProductionSourceCounts frees tag (layerRefinedProductionCanonicalClasses cap classes) := by
  intro output
  exact (counts output).trans
    (congrFun (layer_refined_production_canonical_histogram cap classes bounded) output).symm

/-- Exact source-count representation is always constructible in any
proved degree domain; it is not an extra existence assumption. -/
theorem layer_refined_production_source_classes_counts (frees : FiniteListing F) (tag : F → Nat × Bool)
    (cap : Nat) (bounded : ∀ source, (tag source).fst ≤ cap) :
    LayerRefinedProductionSourceCounts frees tag (layerRefinedProductionSourceClasses frees tag cap) :=
  layer_refined_production_source_counts_canonical frees tag _
    (layer_refined_production_source_entries_counts frees tag) cap
    (layer_refined_production_source_entries_bound frees tag cap bounded)

theorem layer_refined_production_source_classes_shape (frees : FiniteListing F) (tag : F → Nat × Bool) (cap : Nat) :
    LayerRefinedProductionClassesPositive (layerRefinedProductionSourceClasses frees tag cap) ∧
      LayerRefinedProductionClassesUnique (layerRefinedProductionSourceClasses frees tag cap) ∧
        LayerRefinedProductionClassesBounded (layerRefinedProductionSourceClasses frees tag cap) cap :=
  ⟨layer_refined_production_canonical_positive _ _,
    layer_refined_production_canonical_unique _ _, layer_refined_production_canonical_bound _ _⟩

/-- A direct terminal dictionary from the actual tracked source data.
The degree maximum is derived from its finite source listing. -/
noncomputable def layerRefinedProductionTrackedTerminalDictionary (frees : FiniteListing F)
    (value : LayerTrackedValues F) : FiniteWeightedTable LayerRefinedProductionClasses :=
  let cap := layerTrackedDegreeCap frees value
  layerRefinedProductionEscapeDictionary cap
    (layerRefinedProductionSourceClasses frees (layerRefinedProductionTrackedSourceTag value) cap)

theorem layer_refined_production_tracked_terminal_dictionary_exact (frees : FiniteListing F)
    (value : LayerTrackedValues F) (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerTrackedEscapeListing frees value).elements.map (fun escape =>
      observe (layerTrackedRefinedHistogram frees value escape))).sum =
    weightedTableObservation (layerRefinedProductionTrackedTerminalDictionary frees value)
      (fun output => observe (layerRefinedProductionClassHistogram output)) := by
  have bound : ∀ source, (layerRefinedProductionTrackedSourceTag value source).fst ≤
      layerTrackedDegreeCap frees value := layer_tracked_degree_cap_bound frees value
  exact layer_refined_production_tracked_escape_dictionary_sum frees value _
    (layer_refined_production_source_classes_counts frees _ _ bound) _
    (layer_refined_production_source_classes_shape frees _ _).2.2 observe

end ReducibleFlow.Formal


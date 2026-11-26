module
public import LayerRefinedProductionEscapeDictionary

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

theorem layer_refined_production_canonical_idempotent (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    layerRefinedProductionCanonicalClasses cap (layerRefinedProductionCanonicalClasses cap classes) =
      layerRefinedProductionCanonicalClasses cap classes :=
  layer_refined_production_canonical_equal_at_same_bound cap _ _
    (layer_refined_production_canonical_histogram cap classes bounded)

theorem layer_refined_production_canonical_fixed_histogram_injective (cap : Nat)
    (first second : LayerRefinedProductionClasses)
    (firstFixed : layerRefinedProductionCanonicalClasses cap first = first)
    (secondFixed : layerRefinedProductionCanonicalClasses cap second = second)
    (same : layerRefinedProductionClassHistogram first = layerRefinedProductionClassHistogram second) :
    first = second := by
  have canonical := layer_refined_production_canonical_equal_at_same_bound cap first second same
  rw [firstFixed, secondFixed] at canonical
  exact canonical

theorem layer_refined_production_escape_dictionary_fixed (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    WeightedTableKeyProperty (fun output =>
      layerRefinedProductionCanonicalClasses (cap + 1) output = output)
      (layerRefinedProductionEscapeDictionary cap classes) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  exact layer_refined_production_canonical_idempotent _ entry.fst.fst
    (layer_refined_production_escape_raw_degree_support cap classes bounded entry member)

/-- A concrete canonical-key lookup is the exact count of literal
assignments with that whole histogram. Noncanonical queries are not
silently treated as equivalent dictionary keys. -/
theorem layer_refined_production_escape_lookup_literal_count (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (query : LayerRefinedProductionClasses)
    (queryFixed : layerRefinedProductionCanonicalClasses (cap + 1) query = query) :
    weightedTableLookup (layerRefinedProductionEscapeDictionary cap classes) query =
      ((layerRefinedProductionEscapeAssignmentsListing classes).elements.map (fun choices =>
        if layerRefinedProductionEscapeAssignmentHistogram classes choices =
          layerRefinedProductionClassHistogram query then (1 : Int) else 0)).sum := by
  classical
  have exactSum := layer_refined_production_escape_dictionary_literal_sum cap classes bounded
    (fun histogram => if histogram = layerRefinedProductionClassHistogram query then (1 : Int) else 0)
  refine Eq.trans ?_ exactSum.symm
  unfold weightedTableLookup weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have fixed := layer_refined_production_escape_dictionary_fixed cap classes bounded entry member
  by_cases same : entry.fst = query
  · simp only [same, if_true, Int.mul_one]
  · have different : layerRefinedProductionClassHistogram entry.fst ≠
        layerRefinedProductionClassHistogram query := fun equal =>
      same (layer_refined_production_canonical_fixed_histogram_injective
        (cap + 1) entry.fst query fixed queryFixed equal)
    simp only [same, different, if_false]

end ReducibleFlow.Formal


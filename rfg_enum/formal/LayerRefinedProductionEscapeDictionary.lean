module
public import LayerRefinedProductionEscapeClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The terminal dictionary keeps physical degree/shot histograms in
canonical count form instead of expanding one tuple per vertex. -/
def layerRefinedProductionEscapeDictionary (cap : Nat) (classes : LayerRefinedProductionClasses) :
    FiniteWeightedTable LayerRefinedProductionClasses :=
  weightedTableCompact (weightedTablePushforward
    (fun key => layerRefinedProductionCanonicalClasses (cap + 1) key.fst)
    (layerRefinedProductionEscapeRawTable classes))

theorem layer_refined_production_escape_dictionary_observation (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (observe : ((Nat × Bool) → Nat) → Int) :
    weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes)
      (fun output => observe (layerRefinedProductionClassHistogram output)) =
      weightedTableObservation (layerRefinedProductionEscapeRawTable classes)
        (fun key => observe (layerRefinedProductionClassHistogram key.fst)) := by
  rw [layerRefinedProductionEscapeDictionary, weighted_table_compact_observation,
    weighted_table_pushforward_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have outputBound := layer_refined_production_escape_raw_degree_support cap classes bounded entry member
  exact congrArg (fun histogram => entry.snd * observe histogram)
    (layer_refined_production_canonical_histogram (cap + 1) entry.fst.fst outputBound)

/-- The complete canonical dictionary counts every literal independent
exit assignment, with arbitrary joint histogram-sensitive weights. -/
theorem layer_refined_production_escape_dictionary_literal_sum (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap)
    (observe : ((Nat × Bool) → Nat) → Int) :
    ((layerRefinedProductionEscapeAssignmentsListing classes).elements.map (fun choices =>
      observe (layerRefinedProductionEscapeAssignmentHistogram classes choices))).sum =
      weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes)
        (fun output => observe (layerRefinedProductionClassHistogram output)) := by
  rw [layer_refined_production_escape_dictionary_observation cap classes bounded]
  have interpreted := congrArg List.sum (List.map_congr_left
    (l := (layerRefinedProductionEscapeAssignmentsListing classes).elements) (fun choices _ =>
      congrArg observe (layer_refined_production_escape_assignment_histogram classes choices).symm))
  exact interpreted.trans (layer_refined_production_escape_raw_literal_sum classes
    (fun key => observe (layerRefinedProductionClassHistogram key.fst)))

theorem layer_refined_production_escape_dictionary_shape (cap : Nat)
    (classes : LayerRefinedProductionClasses) :
    WeightedTableKeyProperty (fun output => LayerRefinedProductionClassesPositive output ∧
      LayerRefinedProductionClassesUnique output ∧ LayerRefinedProductionClassesBounded output (cap + 1))
      (layerRefinedProductionEscapeDictionary cap classes) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry _
  exact ⟨layer_refined_production_canonical_positive _ _,
    layer_refined_production_canonical_unique _ _, layer_refined_production_canonical_bound _ _⟩

theorem layer_refined_production_escape_dictionary_conservation (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    WeightedTableKeyProperty (fun output =>
      layerRefinedProductionClassTotal output = layerRefinedProductionClassTotal classes ∧
        layerRefinedProductionClassShots output = layerRefinedProductionClassShots classes)
      (layerRefinedProductionEscapeDictionary cap classes) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  have outputBound := layer_refined_production_escape_raw_degree_support cap classes bounded entry member
  obtain ⟨valid, noNew⟩ := layer_refined_production_escape_raw_support classes entry member
  refine ⟨(layer_refined_production_canonical_total _ entry.fst.fst outputBound).trans valid.1, ?_⟩
  have shots := (layer_refined_production_canonical_shots _ entry.fst.fst outputBound).trans valid.2
  simpa only [noNew, Nat.add_zero] using shots

theorem layer_refined_production_escape_choice_count (degree total : Nat) :
    (layerRefinedProductionEscapeChoiceListing degree total).elements.length =
      2 ^ (if degree = 0 then 0 else total) := by
  cases degree with
  | zero => rfl
  | succ degree =>
    simp only [layerRefinedProductionEscapeChoiceListing, predicateListing, listingFromCover,
      uniqueList_eq_of_nodup (predicateCandidates_nodup (finListing total).nodup),
      predicateCandidates_length, fin_listing_length, Nat.succ_ne_zero, if_false]

theorem layer_refined_production_positive_counts_cons (head : (Nat × Bool) × Nat)
    (tail : LayerRefinedProductionClasses) :
    layerRefinedProductionPlainCounts (head :: tail) true =
      (if head.fst.fst = 0 then 0 else head.snd) + layerRefinedProductionPlainCounts tail true := by
  unfold layerRefinedProductionPlainCounts layerRefinedProductionClassWeightedTotal
  simp only [List.map_cons, List.sum_cons]
  cases degree : head.fst.fst with
  | zero => simp
  | succ degree => simp

theorem layer_refined_production_escape_assignment_count (classes : LayerRefinedProductionClasses) :
    (layerRefinedProductionEscapeAssignmentsListing classes).elements.length =
      2 ^ layerRefinedProductionPlainCounts classes true := by
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    change (listProduct (layerRefinedProductionEscapeChoiceListing head.fst.fst head.snd).elements
      (layerRefinedProductionEscapeAssignmentsListing tail).elements).length = _
    rw [listProduct_length, layer_refined_production_escape_choice_count, ih,
      layer_refined_production_positive_counts_cons, Nat.pow_add]

/-- Forgetting the refined histogram yields exactly the plain terminal
factor. This checks the complete mass, not a truncated signature. -/
theorem layer_refined_production_escape_dictionary_marginal (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    weightedTableObservation (layerRefinedProductionEscapeDictionary cap classes) (fun _ => 1) =
      (2 ^ layerRefinedProductionPlainCounts classes true : Nat) := by
  have exactSum := layer_refined_production_escape_dictionary_literal_sum cap classes bounded (fun _ => 1)
  have constant := finite_listing_constant_integer (layerRefinedProductionEscapeAssignmentsListing classes) 1
  rw [cardinality_from_listing _ (layerRefinedProductionEscapeAssignmentsListing classes),
    layer_refined_production_escape_assignment_count, Int.one_mul] at constant
  exact exactSum.symm.trans constant

end ReducibleFlow.Formal


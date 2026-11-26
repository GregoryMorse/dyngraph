module
public import LayerRefinedProductionTableReturnSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem layer_refined_production_classes_bound_mono
    (classes : LayerRefinedProductionClasses) (small large : Nat)
    (bounded : LayerRefinedProductionClassesBounded classes small) (bound : small ≤ large) :
    LayerRefinedProductionClassesBounded classes large :=
  fun entry member => Nat.le_trans (bounded entry member) bound

theorem layer_refined_production_both_classes_degree_support
    (cap : Nat) (previous older : LayerRefinedProductionClasses)
    (previousBound : LayerRefinedProductionClassesBounded previous cap)
    (olderBound : LayerRefinedProductionClassesBounded older cap)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassesBounded key.fst
        (cap + max previousTargets olderTargets))
      (layerRefinedProductionBothClassesTable previous older
        previousTargets olderTargets previousReturn olderReturn) := by
  apply weighted_table_compact_key_property
  apply weighted_table_bind_key_property
  intro first member
  have firstBound := layer_refined_production_classes_degree_support
    cap previousTargets previousReturn previous previousBound first member
  apply weighted_table_pushforward_key_property
  intro second inside
  have secondBound := layer_refined_production_classes_degree_support
    cap olderTargets olderReturn older olderBound second inside
  intro entry entryMember
  rcases List.mem_append.mp entryMember with left | right
  · exact Nat.le_trans (firstBound entry left)
      (Nat.add_le_add_left (Nat.le_max_left _ _) cap)
  · exact Nat.le_trans (secondBound entry right)
      (Nat.add_le_add_left (Nat.le_max_right _ _) cap)

/-- Both cohorts use a common proven domain, so equal degree/shot
histograms have identical numerical keys after canonicalization. -/
def layerRefinedProductionCanonicalBothClassesTable (cap : Nat)
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTablePushforward
    (layerRefinedProductionCanonicalClassKey (cap + max previousTargets olderTargets))
    (layerRefinedProductionBothClassesTable previous older
      previousTargets olderTargets previousReturn olderReturn))

theorem layer_refined_production_canonical_both_classes_observation (cap : Nat)
    (previous older : LayerRefinedProductionClasses)
    (previousBound : LayerRefinedProductionClassesBounded previous cap)
    (olderBound : LayerRefinedProductionClassesBounded older cap)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (observe : LayerRefinedPopulationObservation → Int) :
    weightedTableObservation (layerRefinedProductionCanonicalBothClassesTable cap previous older
      previousTargets olderTargets previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) =
    weightedTableObservation (layerRefinedProductionBothClassesTable previous older
      previousTargets olderTargets previousReturn olderReturn)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  rw [layerRefinedProductionCanonicalBothClassesTable, weighted_table_compact_observation,
    weighted_table_pushforward_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have bounded := layer_refined_production_both_classes_degree_support cap previous older
    previousBound olderBound previousTargets olderTargets previousReturn olderReturn entry member
  exact congrArg (fun value => entry.snd * observe value)
    (layer_refined_production_canonical_key_interpretation _ entry.fst bounded)

theorem layer_refined_production_canonical_both_classes_support (cap : Nat)
    (previous older : LayerRefinedProductionClasses)
    (previousBound : LayerRefinedProductionClassesBounded previous cap)
    (olderBound : LayerRefinedProductionClassesBounded older cap)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    WeightedTableKeyProperty (LayerRefinedProductionClassKeyValid (previous ++ older))
      (layerRefinedProductionCanonicalBothClassesTable cap previous older
        previousTargets olderTargets previousReturn olderReturn) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  have valid := layer_refined_production_both_classes_support previous older
    previousTargets olderTargets previousReturn olderReturn entry member
  have bounded := layer_refined_production_both_classes_degree_support cap previous older
    previousBound olderBound previousTargets olderTargets previousReturn olderReturn entry member
  exact ⟨(layer_refined_production_canonical_total _ entry.fst.fst bounded).trans valid.1,
    (layer_refined_production_canonical_shots _ entry.fst.fst bounded).trans valid.2⟩

theorem layer_refined_production_canonical_both_classes_shape (cap : Nat)
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    WeightedTableKeyProperty (fun key => LayerRefinedProductionClassesPositive key.fst ∧
      LayerRefinedProductionClassesUnique key.fst ∧
        LayerRefinedProductionClassesBounded key.fst (cap + max previousTargets olderTargets))
      (layerRefinedProductionCanonicalBothClassesTable cap previous older
        previousTargets olderTargets previousReturn olderReturn) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry _
  exact ⟨layer_refined_production_canonical_positive _ _,
    layer_refined_production_canonical_unique _ _, layer_refined_production_canonical_bound _ _⟩

theorem layer_refined_production_canonical_both_classes_return_support (cap : Nat)
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) (status : Nat)
    (previousSupport : LayerRefinedProductionClassReturnSupport previous status)
    (olderSupport : LayerRefinedProductionClassReturnSupport older status)
    (previousEligible : previousReturn = true → status = 2)
    (olderEligible : olderReturn = true → status = 2) :
    WeightedTableKeyProperty (fun key => LayerRefinedProductionClassReturnSupport key.fst status)
      (layerRefinedProductionCanonicalBothClassesTable cap previous older
        previousTargets olderTargets previousReturn olderReturn) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  exact layer_refined_production_canonical_return_support _ entry.fst.fst status
    (layer_refined_production_both_classes_return_support previous older previousTargets olderTargets
      previousReturn olderReturn status previousSupport olderSupport previousEligible olderEligible entry member)

end ReducibleFlow.Formal


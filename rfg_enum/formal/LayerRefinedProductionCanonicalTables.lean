module
public import LayerRefinedProductionCanonicalClasses

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

attribute [local irreducible] layerRefinedProductionDegreeClassTable

theorem layer_refined_production_one_class_degree_support
    (oldDegree total targets : Nat) (oldShot eligible : Bool) :
    WeightedTableKeyProperty
      (fun outcome => LayerRefinedProductionClassesBounded outcome.fst (oldDegree + targets))
      (layerRefinedProductionDegreeClassTable oldDegree total targets oldShot eligible) := by
  rw [layerRefinedProductionDegreeClassTable]
  apply weighted_table_compact_key_property
  intro entry member
  obtain ⟨row, _, equal⟩ := List.mem_map.mp member
  subst entry
  intro produced inside
  obtain ⟨cell, _, same⟩ := List.mem_map.mp inside
  subst produced
  exact Nat.add_le_add_left (Nat.le_of_lt_succ cell.val.fst.isLt) oldDegree

theorem layer_refined_production_classes_raw_degree_support (cap targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    WeightedTableKeyProperty
      (fun outcome => LayerRefinedProductionClassesBounded outcome.fst (cap + targets))
      (layerRefinedProductionClassesRawTable targets eligible classes) := by
  induction classes with
  | nil =>
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    intro produced inside
    cases inside
  | cons head tail ih =>
    have headBound := bounded head List.mem_cons_self
    have tailBound : LayerRefinedProductionClassesBounded tail cap := fun entry member =>
      bounded entry (List.mem_cons.mpr (Or.inr member))
    apply weighted_table_bind_key_property
    intro first member
    have firstBound := layer_refined_production_one_class_degree_support
      head.fst.fst head.snd targets head.fst.snd eligible first member
    apply weighted_table_pushforward_key_property
    intro second inside
    have secondBound := ih tailBound second inside
    intro produced producedMember
    rcases List.mem_append.mp producedMember with firstMember | secondMember
    · exact Nat.le_trans (firstBound produced firstMember) (Nat.add_le_add_right headBound targets)
    · exact secondBound produced secondMember

theorem layer_refined_production_classes_degree_support (cap targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    WeightedTableKeyProperty
      (fun outcome => LayerRefinedProductionClassesBounded outcome.fst (cap + targets))
      (layerRefinedProductionClassesTable targets eligible classes) :=
  weighted_table_compact_key_property _ _
    (layer_refined_production_classes_raw_degree_support cap targets eligible classes bounded)

def layerRefinedProductionCanonicalClassKey (cap : Nat) (key : LayerRefinedProductionClassKey) :
    LayerRefinedProductionClassKey := (layerRefinedProductionCanonicalClasses cap key.fst, key.snd)

theorem layer_refined_production_canonical_key_interpretation (cap : Nat)
    (key : LayerRefinedProductionClassKey) (bounded : LayerRefinedProductionClassesBounded key.fst cap) :
    layerRefinedProductionInterpretClassKey (layerRefinedProductionCanonicalClassKey cap key) =
      layerRefinedProductionInterpretClassKey key :=
  Prod.ext (layer_refined_production_canonical_histogram cap key.fst bounded) rfl

/-- Every result uses the same proved degree bound for this input.
Histogram-equivalent states therefore become the same concrete key. -/
def layerRefinedProductionCanonicalClassesTable (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTablePushforward
    (layerRefinedProductionCanonicalClassKey (layerRefinedProductionClassDegreeCap classes + targets))
    (layerRefinedProductionClassesTable targets eligible classes))

theorem layer_refined_production_canonical_classes_table_observation (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (observe : LayerRefinedPopulationObservation → Int) :
    weightedTableObservation (layerRefinedProductionCanonicalClassesTable targets eligible classes)
      (fun key => observe (layerRefinedProductionInterpretClassKey key)) =
      weightedTableObservation (layerRefinedProductionClassesTable targets eligible classes)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  rw [layerRefinedProductionCanonicalClassesTable, weighted_table_compact_observation,
    weighted_table_pushforward_observation]
  unfold weightedTableObservation
  apply congrArg List.sum
  apply List.map_congr_left
  intro entry member
  have bounded := layer_refined_production_classes_degree_support
    (layerRefinedProductionClassDegreeCap classes) targets eligible classes
    (layer_refined_production_class_degree_cap_bound classes) entry member
  exact congrArg (fun value => entry.snd * observe value)
    (layer_refined_production_canonical_key_interpretation _ entry.fst bounded)

theorem layer_refined_production_canonical_key_collision (cap : Nat)
    (first second : LayerRefinedProductionClassKey)
    (same : layerRefinedProductionInterpretClassKey first =
      layerRefinedProductionInterpretClassKey second) :
    layerRefinedProductionCanonicalClassKey cap first =
      layerRefinedProductionCanonicalClassKey cap second := by
  have histogram := congrArg Prod.fst same
  have shots := congrArg Prod.snd same
  exact Prod.ext (layer_refined_production_canonical_equal_at_same_bound cap
    first.fst second.fst histogram) shots

/-- Canonical merged dictionaries retain the complete literal
all-class subset count for every joint histogram/shot observation. -/
theorem layer_refined_production_canonical_classes_literal_sum {V : Type u}
    (targets : FiniteListing V) (eligible : Bool) (classes : LayerRefinedProductionClasses)
    (observe : LayerRefinedPopulationObservation → Int) :
    ((layerRefinedLiteralClassAssignmentsListing targets eligible classes).elements.map (fun rows =>
      observe (layerRefinedLiteralClassObservation targets eligible classes rows))).sum =
      weightedTableObservation
        (layerRefinedProductionCanonicalClassesTable targets.elements.length eligible classes)
        (fun key => observe (layerRefinedProductionInterpretClassKey key)) := by
  rw [layer_refined_production_canonical_classes_table_observation]
  exact layer_refined_production_classes_literal_sum targets eligible classes observe

end ReducibleFlow.Formal


module
public import LayerRefinedProductionDegreeCells
public import FiniteWeightedTableKeyProperties

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerRefinedProductionClasses := List ((Nat × Bool) × Nat)

def layerRefinedProductionClassTotal (classes : LayerRefinedProductionClasses) : Nat :=
  (classes.map Prod.snd).sum

def layerRefinedProductionClassShots (classes : LayerRefinedProductionClasses) : Nat :=
  (classes.map (fun entry => bitValue entry.fst.snd * entry.snd)).sum

theorem layer_refined_production_class_total_append
    (first second : LayerRefinedProductionClasses) :
    layerRefinedProductionClassTotal (first ++ second) =
      layerRefinedProductionClassTotal first + layerRefinedProductionClassTotal second := by
  simp only [layerRefinedProductionClassTotal, List.map_append, List.sum_append]

theorem layer_refined_production_class_shots_append
    (first second : LayerRefinedProductionClasses) :
    layerRefinedProductionClassShots (first ++ second) =
      layerRefinedProductionClassShots first + layerRefinedProductionClassShots second := by
  simp only [layerRefinedProductionClassShots, List.map_append, List.sum_append]

def layerRefinedProductionJoinClassKeys
    (first second : LayerRefinedProductionClassKey) : LayerRefinedProductionClassKey :=
  (first.fst ++ second.fst, first.snd + second.snd)

def LayerRefinedProductionClassKeyValid (parent : LayerRefinedProductionClasses)
    (outcome : LayerRefinedProductionClassKey) : Prop :=
  layerRefinedProductionClassTotal outcome.fst = layerRefinedProductionClassTotal parent ∧
    layerRefinedProductionClassShots outcome.fst =
      layerRefinedProductionClassShots parent + outcome.snd

theorem layer_refined_production_one_class_support (oldDegree : Nat)
    (total targets : Nat) (oldShot eligible : Bool) :
    WeightedTableKeyProperty
      (LayerRefinedProductionClassKeyValid [((oldDegree, oldShot), total)])
      (layerRefinedProductionDegreeClassTable oldDegree total targets oldShot eligible) := by
  apply weighted_table_compact_key_property
  intro entry member
  obtain ⟨row, _, equal⟩ := List.mem_map.mp member
  subst entry
  constructor
  · exact layer_refined_production_degree_row_total oldDegree total targets oldShot eligible row
  · simpa only [layerRefinedProductionClassShots, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] using
        layer_refined_production_degree_row_shot_total oldDegree total targets oldShot eligible row

theorem layer_refined_production_join_class_support
    (firstParent secondParent : LayerRefinedProductionClasses)
    (first second : LayerRefinedProductionClassKey)
    (firstValid : LayerRefinedProductionClassKeyValid firstParent first)
    (secondValid : LayerRefinedProductionClassKeyValid secondParent second) :
    LayerRefinedProductionClassKeyValid (firstParent ++ secondParent)
      (layerRefinedProductionJoinClassKeys first second) := by
  constructor
  · change layerRefinedProductionClassTotal (first.fst ++ second.fst) = _
    rw [layer_refined_production_class_total_append, firstValid.1, secondValid.1,
      layer_refined_production_class_total_append]
  · change layerRefinedProductionClassShots (first.fst ++ second.fst) =
      layerRefinedProductionClassShots (firstParent ++ secondParent) + (first.snd + second.snd)
    rw [layer_refined_production_class_shots_append, firstValid.2, secondValid.2,
      layer_refined_production_class_shots_append]
    omega

/-- Fully numerical _cls traversal over the supplied dynamic list of
old degree/shot classes, with no global degree cutoff or chosen state. -/
def layerRefinedProductionClassesRawTable (targets : Nat) (eligible : Bool) :
    LayerRefinedProductionClasses → FiniteWeightedTable LayerRefinedProductionClassKey
  | [] => [(([], 0), 1)]
  | entry :: rest =>
    weightedTableBind
      (layerRefinedProductionDegreeClassTable entry.fst.fst entry.snd targets entry.fst.snd eligible)
      (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
        (layerRefinedProductionClassesRawTable targets eligible rest))

theorem layer_refined_production_classes_raw_support (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) :
    WeightedTableKeyProperty (LayerRefinedProductionClassKeyValid classes)
      (layerRefinedProductionClassesRawTable targets eligible classes) := by
  induction classes with
  | nil =>
    intro entry member
    have equal := List.mem_singleton.mp member
    subst entry
    exact ⟨rfl, rfl⟩
  | cons head tail ih =>
    apply weighted_table_bind_key_property
    intro first member
    have firstValid := layer_refined_production_one_class_support
      head.fst.fst head.snd targets head.fst.snd eligible first member
    apply weighted_table_pushforward_key_property
    intro second inside
    have joined := layer_refined_production_join_class_support [head] tail
      first.fst second.fst firstValid (ih second inside)
    exact joined

def layerRefinedProductionClassesTable (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) : FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (layerRefinedProductionClassesRawTable targets eligible classes)

theorem layer_refined_production_classes_support (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) :
    WeightedTableKeyProperty (LayerRefinedProductionClassKeyValid classes)
      (layerRefinedProductionClassesTable targets eligible classes) :=
  weighted_table_compact_key_property _ _
    (layer_refined_production_classes_raw_support targets eligible classes)

theorem layer_refined_production_classes_table_observation (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (observe : LayerRefinedProductionClassKey → Int) :
    weightedTableObservation (layerRefinedProductionClassesTable targets eligible classes) observe =
      weightedTableObservation (layerRefinedProductionClassesRawTable targets eligible classes) observe :=
  weighted_table_compact_observation _ observe

def layerRefinedProductionBothClassesTable (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  weightedTableCompact (weightedTableBind
    (layerRefinedProductionClassesTable previousTargets previousReturn previous)
    (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
      (layerRefinedProductionClassesTable olderTargets olderReturn older)))

theorem layer_refined_production_both_classes_support
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) :
    WeightedTableKeyProperty (LayerRefinedProductionClassKeyValid (previous ++ older))
      (layerRefinedProductionBothClassesTable previous older
        previousTargets olderTargets previousReturn olderReturn) := by
  apply weighted_table_compact_key_property
  apply weighted_table_bind_key_property
  intro first member
  have firstValid := layer_refined_production_classes_support previousTargets previousReturn previous first member
  apply weighted_table_pushforward_key_property
  intro second inside
  exact layer_refined_production_join_class_support previous older first.fst second.fst firstValid
    (layer_refined_production_classes_support olderTargets olderReturn older second inside)

theorem layer_refined_production_both_classes_observation
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool)
    (observe : LayerRefinedProductionClassKey → Int) :
    weightedTableObservation (layerRefinedProductionBothClassesTable previous older
      previousTargets olderTargets previousReturn olderReturn) observe =
      weightedTableObservation (layerRefinedProductionClassesTable previousTargets previousReturn previous)
        (fun first => weightedTableObservation (layerRefinedProductionClassesTable olderTargets olderReturn older)
          (fun second => observe (layerRefinedProductionJoinClassKeys first second))) := by
  rw [layerRefinedProductionBothClassesTable, weighted_table_compact_observation,
    weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro first
  exact weighted_table_pushforward_observation (layerRefinedProductionJoinClassKeys first) _ observe

end ReducibleFlow.Formal


module
public import LayerRefinedProductionCacheTermination

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

attribute [local irreducible] layerRefinedProductionDegreeClassTable

theorem layer_refined_production_return_support_append
    (first second : LayerRefinedProductionClasses) (status : Nat)
    (firstSupport : LayerRefinedProductionClassReturnSupport first status)
    (secondSupport : LayerRefinedProductionClassReturnSupport second status) :
    LayerRefinedProductionClassReturnSupport (first ++ second) status := by
  intro entry member positive shot
  rcases List.mem_append.mp member with left | right
  · exact firstSupport entry left positive shot
  · exact secondSupport entry right positive shot

theorem layer_refined_production_return_support_next_status
    (classes : LayerRefinedProductionClasses) (status : Nat) (pickedReturn : Bool)
    (support : LayerRefinedProductionClassReturnSupport classes status) :
    LayerRefinedProductionClassReturnSupport classes (if pickedReturn then 2 else status) := by
  intro entry member positive shot
  cases pickedReturn with
  | false => exact support entry member positive shot
  | true => rfl

/-- Every positive outgoing row inherits an old shot or selects an
eligible new one. Zero populations cannot manufacture a return flag. -/
theorem layer_refined_production_row_return_support (oldDegree total targets : Nat)
    (oldShot eligible : Bool) (status : Nat)
    (oldSupport : 0 < total → oldShot = true → status = 2)
    (eligibleSupport : eligible = true → status = 2)
    (row : LayerRefinedProductionDegreeRow total targets oldShot eligible) :
    LayerRefinedProductionClassReturnSupport
      (layerRefinedProductionDegreeRowClasses oldDegree total targets oldShot eligible row) status := by
  intro entry member positive shot
  obtain ⟨cell, _, same⟩ := List.mem_map.mp member
  subst entry
  change (oldShot || cell.val.snd) = true at shot
  rcases Bool.or_eq_true_iff.mp shot with old | new
  · have massBound := Nat.le_of_lt_succ (row.val cell).isLt
    have totalPositive : 0 < total := by omega
    exact oldSupport totalPositive old
  · exact eligibleSupport (cell.property new).2

theorem layer_refined_production_one_class_return_support (oldDegree total targets : Nat)
    (oldShot eligible : Bool) (status : Nat)
    (oldSupport : 0 < total → oldShot = true → status = 2)
    (eligibleSupport : eligible = true → status = 2) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassReturnSupport key.fst status)
      (layerRefinedProductionDegreeClassTable oldDegree total targets oldShot eligible) := by
  rw [layerRefinedProductionDegreeClassTable]
  apply weighted_table_compact_key_property
  intro entry member
  obtain ⟨row, _, same⟩ := List.mem_map.mp member
  subst entry
  exact layer_refined_production_row_return_support oldDegree total targets
    oldShot eligible status oldSupport eligibleSupport row

theorem layer_refined_production_classes_raw_return_support (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (status : Nat)
    (support : LayerRefinedProductionClassReturnSupport classes status)
    (eligibleSupport : eligible = true → status = 2) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassReturnSupport key.fst status)
      (layerRefinedProductionClassesRawTable targets eligible classes) := by
  induction classes with
  | nil =>
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    intro produced inside
    cases inside
  | cons head tail ih =>
    have oldSupport : 0 < head.snd → head.fst.snd = true → status = 2 :=
      fun positive shot => support head List.mem_cons_self positive shot
    have tailSupport : LayerRefinedProductionClassReturnSupport tail status :=
      fun entry member => support entry (List.mem_cons.mpr (Or.inr member))
    apply weighted_table_bind_key_property
    intro first member
    have firstSupport := layer_refined_production_one_class_return_support
      head.fst.fst head.snd targets head.fst.snd eligible status oldSupport eligibleSupport first member
    apply weighted_table_pushforward_key_property
    intro second inside
    exact layer_refined_production_return_support_append first.fst.fst second.fst.fst status
      firstSupport (ih tailSupport second inside)

theorem layer_refined_production_classes_return_support (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (status : Nat)
    (support : LayerRefinedProductionClassReturnSupport classes status)
    (eligibleSupport : eligible = true → status = 2) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassReturnSupport key.fst status)
      (layerRefinedProductionClassesTable targets eligible classes) :=
  weighted_table_compact_key_property _ _
    (layer_refined_production_classes_raw_return_support targets eligible classes status support eligibleSupport)

theorem layer_refined_production_both_classes_return_support
    (previous older : LayerRefinedProductionClasses)
    (previousTargets olderTargets : Nat) (previousReturn olderReturn : Bool) (status : Nat)
    (previousSupport : LayerRefinedProductionClassReturnSupport previous status)
    (olderSupport : LayerRefinedProductionClassReturnSupport older status)
    (previousEligible : previousReturn = true → status = 2)
    (olderEligible : olderReturn = true → status = 2) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassReturnSupport key.fst status)
      (layerRefinedProductionBothClassesTable previous older previousTargets olderTargets previousReturn olderReturn) := by
  apply weighted_table_compact_key_property
  apply weighted_table_bind_key_property
  intro first member
  have firstSupport := layer_refined_production_classes_return_support
    previousTargets previousReturn previous status previousSupport previousEligible first member
  apply weighted_table_pushforward_key_property
  intro second inside
  exact layer_refined_production_return_support_append first.fst.fst second.fst.fst status firstSupport
    (layer_refined_production_classes_return_support
      olderTargets olderReturn older status olderSupport olderEligible second inside)

theorem layer_refined_production_canonical_table_return_support (targets : Nat) (eligible : Bool)
    (classes : LayerRefinedProductionClasses) (status : Nat)
    (support : LayerRefinedProductionClassReturnSupport classes status)
    (eligibleSupport : eligible = true → status = 2) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassReturnSupport key.fst status)
      (layerRefinedProductionCanonicalClassesTable targets eligible classes) := by
  apply weighted_table_compact_key_property
  apply weighted_table_pushforward_key_property
  intro entry member
  exact layer_refined_production_canonical_return_support _ entry.fst.fst status
    (layer_refined_production_classes_return_support targets eligible classes status support eligibleSupport entry member)

end ReducibleFlow.Formal


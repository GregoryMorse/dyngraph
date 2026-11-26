module
public import LayerRefinedProductionEscapeCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerRefinedProductionEscapeRawTable :
    LayerRefinedProductionClasses → FiniteWeightedTable LayerRefinedProductionClassKey
  | [] => [(([], 0), 1)]
  | head :: tail => weightedTableBind
      (layerRefinedProductionEscapeClassTable head.fst.fst head.snd head.fst.snd)
      (fun first => weightedTablePushforward (layerRefinedProductionJoinClassKeys first)
        (layerRefinedProductionEscapeRawTable tail))

abbrev LayerRefinedProductionEscapeAssignments : LayerRefinedProductionClasses → Type
  | [] => PUnit
  | head :: tail => LayerRefinedProductionEscapeChoice head.fst.fst head.snd ×
      LayerRefinedProductionEscapeAssignments tail

noncomputable def layerRefinedProductionEscapeAssignmentsListing :
    (classes : LayerRefinedProductionClasses) →
      FiniteListing (LayerRefinedProductionEscapeAssignments classes)
  | [] => {
      elements := [PUnit.unit]
      nodup := by simp
      complete := by intro item; cases item; simp }
  | head :: tail => productListing
      (layerRefinedProductionEscapeChoiceListing head.fst.fst head.snd)
      (layerRefinedProductionEscapeAssignmentsListing tail)

noncomputable def layerRefinedProductionEscapeAssignmentKey :
    (classes : LayerRefinedProductionClasses) →
      LayerRefinedProductionEscapeAssignments classes → LayerRefinedProductionClassKey
  | [], _ => ([], 0)
  | head :: tail, choices => layerRefinedProductionJoinClassKeys
      (layerRefinedProductionEscapeChoiceKey head.fst.fst head.snd head.fst.snd choices.fst)
      (layerRefinedProductionEscapeAssignmentKey tail choices.snd)

noncomputable def layerRefinedProductionEscapeAssignmentHistogram :
    (classes : LayerRefinedProductionClasses) →
      LayerRefinedProductionEscapeAssignments classes → (Nat × Bool) → Nat
  | [], _ => fun _ => 0
  | head :: tail, choices => fun output =>
      layerRefinedProductionEscapeChoiceHistogram head.fst.fst head.snd head.fst.snd choices.fst output +
        layerRefinedProductionEscapeAssignmentHistogram tail choices.snd output

theorem layer_refined_production_escape_assignment_histogram
    (classes : LayerRefinedProductionClasses) (choices : LayerRefinedProductionEscapeAssignments classes) :
    layerRefinedProductionClassHistogram (layerRefinedProductionEscapeAssignmentKey classes choices).fst =
      layerRefinedProductionEscapeAssignmentHistogram classes choices := by
  induction classes with
  | nil => rfl
  | cons head tail ih =>
    change layerRefinedProductionClassHistogram
      ((layerRefinedProductionEscapeChoiceKey head.fst.fst head.snd head.fst.snd choices.fst).fst ++
        (layerRefinedProductionEscapeAssignmentKey tail choices.snd).fst) = _
    rw [layer_refined_production_histogram_append,
      layer_refined_production_escape_choice_histogram, ih choices.snd]
    rfl

/-- The full class-family terminal identity permits arbitrary joint
observations. Distinct classes and exit assignments may collide. -/
theorem layer_refined_production_escape_raw_literal_sum
    (classes : LayerRefinedProductionClasses) (observe : LayerRefinedProductionClassKey → Int) :
    ((layerRefinedProductionEscapeAssignmentsListing classes).elements.map (fun choices =>
      observe (layerRefinedProductionEscapeAssignmentKey classes choices))).sum =
      weightedTableObservation (layerRefinedProductionEscapeRawTable classes) observe := by
  induction classes generalizing observe with
  | nil =>
    simp [layerRefinedProductionEscapeAssignmentsListing, layerRefinedProductionEscapeAssignmentKey,
      layerRefinedProductionEscapeRawTable, weightedTableObservation]
  | cons head tail ih =>
    let headListing := layerRefinedProductionEscapeChoiceListing head.fst.fst head.snd
    let tailListing := layerRefinedProductionEscapeAssignmentsListing tail
    let tailObserve := fun first : LayerRefinedProductionClassKey =>
      weightedTableObservation (layerRefinedProductionEscapeRawTable tail)
        (fun second => observe (layerRefinedProductionJoinClassKeys first second))
    have split := weighted_product_sum_integer headListing tailListing (fun choices =>
      observe (layerRefinedProductionJoinClassKeys
        (layerRefinedProductionEscapeChoiceKey head.fst.fst head.snd head.fst.snd choices.fst)
        (layerRefinedProductionEscapeAssignmentKey tail choices.snd)))
    have inner : ∀ first,
        (tailListing.elements.map (fun second => observe (layerRefinedProductionJoinClassKeys
          (layerRefinedProductionEscapeChoiceKey head.fst.fst head.snd head.fst.snd first)
          (layerRefinedProductionEscapeAssignmentKey tail second)))).sum =
        tailObserve (layerRefinedProductionEscapeChoiceKey head.fst.fst head.snd head.fst.snd first) := by
      intro first
      exact ih (fun second => observe (layerRefinedProductionJoinClassKeys
        (layerRefinedProductionEscapeChoiceKey head.fst.fst head.snd head.fst.snd first) second))
    have flattened := congrArg List.sum (List.map_congr_left
      (l := headListing.elements) (fun first _ => inner first))
    have counted := layer_refined_production_escape_class_literal_sum
      head.fst.fst head.snd head.fst.snd tailObserve
    refine split.trans (flattened.trans (counted.trans ?_))
    rw [layerRefinedProductionEscapeRawTable, weighted_table_bind_observation]
    apply weighted_table_observation_congr
    intro first
    exact (weighted_table_pushforward_observation
      (layerRefinedProductionJoinClassKeys first) _ observe).symm

theorem layer_refined_production_escape_class_key_support (degree total : Nat) (shot : Bool) :
    WeightedTableKeyProperty
      (fun key => LayerRefinedProductionClassKeyValid [((degree, shot), total)] key ∧ key.snd = 0)
      (layerRefinedProductionEscapeClassTable degree total shot) := by
  intro entry member
  obtain ⟨mass, shots, noNew⟩ := layer_refined_production_escape_class_support degree total shot entry member
  refine ⟨⟨?_, ?_⟩, noNew⟩
  · simpa only [layerRefinedProductionClassTotal, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] using mass
  · simpa only [noNew, layerRefinedProductionClassShots, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero] using shots

theorem layer_refined_production_escape_raw_support (classes : LayerRefinedProductionClasses) :
    WeightedTableKeyProperty (fun key => LayerRefinedProductionClassKeyValid classes key ∧ key.snd = 0)
      (layerRefinedProductionEscapeRawTable classes) := by
  induction classes with
  | nil =>
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  | cons head tail ih =>
    apply weighted_table_bind_key_property
    intro first member
    have firstSupport := layer_refined_production_escape_class_key_support
      head.fst.fst head.snd head.fst.snd first member
    apply weighted_table_pushforward_key_property
    intro second inside
    have secondSupport := ih second inside
    refine ⟨layer_refined_production_join_class_support [head] tail
      first.fst second.fst firstSupport.1 secondSupport.1, ?_⟩
    change first.fst.snd + second.fst.snd = 0
    rw [firstSupport.2, secondSupport.2]

theorem layer_refined_production_escape_class_degree_support (cap degree total : Nat) (shot : Bool)
    (bounded : degree ≤ cap) :
    WeightedTableKeyProperty (fun key => LayerRefinedProductionClassesBounded key.fst (cap + 1))
      (layerRefinedProductionEscapeClassTable degree total shot) := by
  intro entry member
  by_cases zero : degree = 0
  · rw [layerRefinedProductionEscapeClassTable, if_pos zero] at member
    have same := List.mem_singleton.mp member
    subst entry
    intro produced inside
    have same := List.mem_singleton.mp inside
    subst produced
    exact Nat.succ_le_succ (Nat.zero_le cap)
  · rw [layerRefinedProductionEscapeClassTable, if_neg zero] at member
    obtain ⟨picked, _, same⟩ := List.mem_map.mp member
    subst entry
    intro produced inside
    rcases List.mem_cons.mp inside with first | rest
    · subst produced
      exact Nat.le_trans bounded (Nat.le_succ cap)
    · have same := List.mem_singleton.mp rest
      subst produced
      exact Nat.succ_le_succ bounded

theorem layer_refined_production_escape_raw_degree_support (cap : Nat)
    (classes : LayerRefinedProductionClasses) (bounded : LayerRefinedProductionClassesBounded classes cap) :
    WeightedTableKeyProperty (fun key => LayerRefinedProductionClassesBounded key.fst (cap + 1))
      (layerRefinedProductionEscapeRawTable classes) := by
  induction classes with
  | nil =>
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    intro produced inside
    cases inside
  | cons head tail ih =>
    have headBound := bounded head List.mem_cons_self
    have tailBound : LayerRefinedProductionClassesBounded tail cap :=
      fun entry member => bounded entry (List.mem_cons.mpr (Or.inr member))
    apply weighted_table_bind_key_property
    intro first member
    have firstBound := layer_refined_production_escape_class_degree_support
      cap head.fst.fst head.snd head.fst.snd headBound first member
    apply weighted_table_pushforward_key_property
    intro second inside
    have secondBound := ih tailBound second inside
    intro produced producedMember
    rcases List.mem_append.mp producedMember with left | right
    · exact firstBound produced left
    · exact secondBound produced right

end ReducibleFlow.Formal


module
public import WeightedRowCapacities
public import ForestBlocks

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w} {V : Type u}

theorem weighted_allowed_subset_sieve (population : FiniteListing A) (events : FiniteListing C)
    (hit : A → C → Prop) (weight : A → Int) :
    ((fullHitListing population events hit).elements.map (fun a => weight a.val)).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        AlternatingSign (events.elements.length - selectionSize events.elements selected) *
        (((allowedHitListing population events hit selected).elements.map
          (fun a => weight a.val)).sum))).sum := by
  classical
  have intersections : ∀ selected,
      AlternatingSign (events.elements.length - selectionSize events.elements selected) *
      (((allowedHitListing population events hit selected).elements.map
        (fun a => weight a.val)).sum) =
      (population.elements.map (fun a => if HitAllowed events.elements (hit a) selected then
        AlternatingSign (events.elements.length - selectionSize events.elements selected) * weight a else 0)).sum := by
    intro selected
    rw [allowedHitListing, weighted_subtype_sum_integer, ← sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases allowed : HitAllowed events.elements (hit a) selected <;> simp [allowed]
  rw [show ((predicateCandidates events.elements).map (fun selected =>
        AlternatingSign (events.elements.length - selectionSize events.elements selected) *
        (((allowedHitListing population events hit selected).elements.map
          (fun a => weight a.val)).sum))).sum =
      ((predicateCandidates events.elements).map (fun selected =>
        (population.elements.map (fun a => if HitAllowed events.elements (hit a) selected then
          AlternatingSign (events.elements.length - selectionSize events.elements selected) * weight a else 0)).sum)).sum
      from congrArg List.sum (List.map_congr_left (fun selected _ => intersections selected))]
  rw [sum_map_exchange_integer]
  have evaluated : (population.elements.map (fun a =>
      ((predicateCandidates events.elements).map (fun selected =>
        if HitAllowed events.elements (hit a) selected then
          AlternatingSign (events.elements.length - selectionSize events.elements selected) * weight a else 0)).sum)).sum =
      (population.elements.map (fun a => if AllHit events.elements (hit a) then weight a else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have factors : (fun selected : C → Prop => if HitAllowed events.elements (hit a) selected then
        AlternatingSign (events.elements.length - selectionSize events.elements selected) * weight a else 0) =
        (fun selected => (if HitAllowed events.elements (hit a) selected then
          AlternatingSign (events.elements.length - selectionSize events.elements selected) else 0) * weight a) := by
      funext selected
      by_cases allowed : HitAllowed events.elements (hit a) selected <;> simp [allowed]
    rw [factors, sum_map_mul_right_integer]
    change SupersetSieve events.elements (hit a) * weight a = _
    rw [signed_superset_sieve events.nodup]
    by_cases every : AllHit events.elements (hit a) <;> simp [every]
  rw [evaluated, fullHitListing, weighted_subtype_sum_integer]

def OptionalRootRelation (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // ∀ a b, E a b → ¬ selected b ∧ a ≠ b}

def optionalRootForest {selected : V → Prop} (forest : ParentForest V selected)
    (optional : OptionalRootRelation V selected) : RawInverseForest V selected :=
  ⟨forest, optional.val, optional.property⟩

theorem forest_root_graph_optional {selected : V → Prop} (data : RawInverseForest V selected)
    (owners : ForestOwners data.forest) :
    ForestRootGraph (expandedForest data) owners = ForestRootGraph data.optional owners := by
  funext a b
  apply propext
  constructor
  · intro ⟨different, x, owner, edge⟩
    rcases edge with forced | optional
    · exact False.elim (b.property forced.1)
    · exact ⟨different, x, owner, optional⟩
  · intro ⟨different, x, owner, optional⟩
    exact ⟨different, x, owner, Or.inr optional⟩

def QuotientOptionalGraph (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) :=
  {optional : OptionalRootRelation V selected //
    Strong (ForestRootGraph optional.val (resolveForestOwners forest vertices)) ∧
    HasUnpointedHeader (ForestRootGraph optional.val (resolveForestOwners forest vertices))}

noncomputable def quotientOptionalGraphListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) : FiniteListing (QuotientOptionalGraph vertices forest) :=
  subtypeListing (subtypeListing (relationListing vertices.elements vertices.complete) _) _

noncomputable def forestLeafListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) : FiniteListing {v // SelectedForestLeaf forest v} :=
  subtypeListing vertices _

def ForestLeafRowHit {selected : V → Prop} {forest : ParentForest V selected}
    {vertices : FiniteListing V} (graph : QuotientOptionalGraph vertices forest)
    (leaf : {v // SelectedForestLeaf forest v}) : Prop := ∃ b, graph.val.val leaf.val b

theorem optional_forest_strong_iff_rows (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (graph : QuotientOptionalGraph vertices forest) :
    Strong (expandedForest (optionalRootForest forest graph.val)) ↔
      AllHit (forestLeafListing vertices forest).elements (ForestLeafRowHit graph) := by
  let data := optionalRootForest forest graph.val
  let owners := resolveForestOwners forest vertices
  have connectivity := forest_strong_iff vertices forest owners (expanded_forest_compatible data)
  have quotientStrong : Strong (ForestRootGraph (expandedForest data) owners) := by
    exact (Iff.of_eq (congrArg Strong (forest_root_graph_optional data owners))).mpr graph.property.1
  constructor
  · intro strong leaf _
    obtain ⟨b, edge⟩ := (connectivity.mp strong).2 leaf.val leaf.property
    rcases edge with forced | optional
    · exact False.elim (b.property forced.1)
    · exact ⟨b.val, optional⟩
  · intro rows
    apply connectivity.mpr
    refine ⟨quotientStrong, ?_⟩
    intro v leaf
    obtain ⟨b, edge⟩ := rows ⟨v, leaf⟩ ((forestLeafListing vertices forest).complete _)
    exact ⟨⟨b, (graph.val.property v b edge).1⟩, Or.inr edge⟩

theorem optional_forest_valid_header (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (graph : QuotientOptionalGraph vertices forest)
    (rows : AllHit (forestLeafListing vertices forest).elements (ForestLeafRowHit graph)) :
    HasUnpointedHeader (expandedForest (optionalRootForest forest graph.val)) := by
  let data := optionalRootForest forest graph.val
  have valid := compatible_forest_header_iff vertices forest (resolveForestOwners forest vertices)
    (expanded_forest_compatible data) (expanded_forest_loopless data)
    ((optional_forest_strong_iff_rows vertices forest graph).mpr rows)
  have quotientValid : HasUnpointedHeader
      (ForestRootGraph (expandedForest data) (resolveForestOwners forest vertices)) :=
    (Iff.of_eq (congrArg HasUnpointedHeader
      (forest_root_graph_optional data (resolveForestOwners forest vertices)))).mpr graph.property.2
  exact valid.mpr quotientValid

noncomputable def strongOptionalForestListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) :
    FiniteListing {graph : QuotientOptionalGraph vertices forest //
      Strong (expandedForest (optionalRootForest forest graph.val))} :=
  subtypeListing (quotientOptionalGraphListing vertices forest) _

/-- The inner leaf-row inclusion-exclusion on a fixed independent
predecessor forest. The family fixes a strong valid-header root quotient
but does not assume strong connectivity before the leaf-row test. -/
theorem forest_leaf_row_mass_sieve (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) :
    ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
      (graphMassWeight vertices capacity
        (expandedForest (optionalRootForest forest graph.val.val)) : Int))).sum =
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
        (((allowedHitListing (quotientOptionalGraphListing vertices forest)
          (forestLeafListing vertices forest) ForestLeafRowHit allowed).elements.map (fun graph =>
          (graphMassWeight vertices capacity
            (expandedForest (optionalRootForest forest graph.val.val)) : Int))).sum))).sum := by
  classical
  let weight : QuotientOptionalGraph vertices forest → Int := fun graph =>
    (graphMassWeight vertices capacity (expandedForest (optionalRootForest forest graph.val)) : Int)
  have sieve := weighted_allowed_subset_sieve (quotientOptionalGraphListing vertices forest)
    (forestLeafListing vertices forest) ForestLeafRowHit weight
  have original : ((strongOptionalForestListing vertices forest).elements.map (fun graph =>
      (graphMassWeight vertices capacity
        (expandedForest (optionalRootForest forest graph.val.val)) : Int))).sum =
      ((fullHitListing (quotientOptionalGraphListing vertices forest)
        (forestLeafListing vertices forest) ForestLeafRowHit).elements.map (fun graph => weight graph.val)).sum := by
    unfold strongOptionalForestListing fullHitListing
    rw [weighted_subtype_sum_integer (quotientOptionalGraphListing vertices forest)
        (fun graph => Strong (expandedForest (optionalRootForest forest graph.val))) weight,
      weighted_subtype_sum_integer (quotientOptionalGraphListing vertices forest)
        (fun graph => AllHit (forestLeafListing vertices forest).elements (ForestLeafRowHit graph)) weight]
    exact congrArg List.sum (List.map_congr_left (fun graph _ => by
      rw [propext (optional_forest_strong_iff_rows vertices forest graph)]))
  exact original.trans sieve

end ReducibleFlow.Formal


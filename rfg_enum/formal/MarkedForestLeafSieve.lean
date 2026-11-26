module
public import ProtectedOuterSieve
public import IndependentForestListing

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def MarkedQuotientOptionalGraph (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) :=
  {optional : OptionalRootRelation V selected //
    let quotient := ForestRootGraph optional.val (resolveForestOwners forest vertices)
    Strong quotient ∧ T1T2Collapse quotient a ∧ T1T2Collapse quotient b}

noncomputable def markedQuotientOptionalGraphListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) :
    FiniteListing (MarkedQuotientOptionalGraph vertices forest a b) :=
  subtypeListing (subtypeListing (relationListing vertices.elements vertices.complete) _) _

def MarkedForestLeafRowHit {vertices : FiniteListing V} {selected : V → Prop}
    {forest : ParentForest V selected} {a b : ForestRoot forest}
    (graph : MarkedQuotientOptionalGraph vertices forest a b)
    (leaf : {v // SelectedForestLeaf forest v}) : Prop := ∃ r, graph.val.val leaf.val r

theorem marked_optional_forest_strong_iff_rows (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest)
    (graph : MarkedQuotientOptionalGraph vertices forest a b) :
    Strong (expandedForest (optionalRootForest forest graph.val)) ↔
      AllHit (forestLeafListing vertices forest).elements (MarkedForestLeafRowHit graph) := by
  let data := optionalRootForest forest graph.val
  let owners := resolveForestOwners forest vertices
  have connectivity := forest_strong_iff vertices forest owners (expanded_forest_compatible data)
  have quotientStrong : Strong (ForestRootGraph (expandedForest data) owners) :=
    (Iff.of_eq (congrArg Strong (forest_root_graph_optional data owners))).mpr graph.property.1
  constructor
  · intro strong leaf _
    obtain ⟨r, edge⟩ := (connectivity.mp strong).2 leaf.val leaf.property
    exact ⟨r.val, edge.resolve_left (fun forced => r.property forced.1)⟩
  · intro rows
    apply connectivity.mpr
    refine ⟨quotientStrong, ?_⟩
    intro v leaf
    obtain ⟨r, edge⟩ := rows ⟨v, leaf⟩ ((forestLeafListing vertices forest).complete _)
    exact ⟨⟨r, (graph.val.property v r edge).1⟩, Or.inr edge⟩

theorem marked_optional_forest_two_headers (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest)
    (graph : MarkedQuotientOptionalGraph vertices forest a b)
    (rows : AllHit (forestLeafListing vertices forest).elements (MarkedForestLeafRowHit graph)) :
    T1T2Collapse (expandedForest (optionalRootForest forest graph.val)) a.val ∧
      T1T2Collapse (expandedForest (optionalRootForest forest graph.val)) b.val := by
  let data := optionalRootForest forest graph.val
  let owners := resolveForestOwners forest vertices
  have valid := compatible_forest_two_marks_iff vertices forest owners
    (expanded_forest_compatible data) (expanded_forest_loopless data)
    ((marked_optional_forest_strong_iff_rows vertices forest a b graph).mpr rows)
    a.val b.val a.property b.property
  apply valid.mpr
  exact (Iff.of_eq (congrArg (fun quotient => T1T2Collapse quotient a ∧ T1T2Collapse quotient b)
    (forest_root_graph_optional data owners))).mpr graph.property.2

abbrev MarkedStrongOptionalForest (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) :=
  {graph : MarkedQuotientOptionalGraph vertices forest a b //
    Strong (expandedForest (optionalRootForest forest graph.val))}

noncomputable def markedStrongOptionalForestListing (vertices : FiniteListing V) {selected : V → Prop}
    (forest : ParentForest V selected) (a b : ForestRoot forest) :
    FiniteListing (MarkedStrongOptionalForest vertices forest a b) :=
  subtypeListing (markedQuotientOptionalGraphListing vertices forest a b) _

/-- The leaf-row sieve is unchanged by prescribing two valid roots of
the quotient; its population still consists of actual optional graphs. -/
theorem marked_forest_leaf_row_mass_sieve (vertices : FiniteListing V) (capacity : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest) :
    ((markedStrongOptionalForestListing vertices forest a b).elements.map
      (fun graph => (graphMassWeight vertices capacity graph.val.val.val : Int))).sum =
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (((allowedHitListing (markedQuotientOptionalGraphListing vertices forest a b)
            (forestLeafListing vertices forest) MarkedForestLeafRowHit allowed).elements.map
            (fun graph => (graphMassWeight vertices capacity graph.val.val.val : Int))).sum))).sum := by
  classical
  let population := markedQuotientOptionalGraphListing vertices forest a b
  let events := forestLeafListing vertices forest
  let weight : MarkedQuotientOptionalGraph vertices forest a b → Int :=
    fun graph => (graphMassWeight vertices capacity graph.val.val : Int)
  have sieve := weighted_allowed_subset_sieve population events MarkedForestLeafRowHit weight
  have original : ((markedStrongOptionalForestListing vertices forest a b).elements.map
      (fun graph => (graphMassWeight vertices capacity graph.val.val.val : Int))).sum =
      ((fullHitListing population events MarkedForestLeafRowHit).elements.map (fun graph => weight graph.val)).sum := by
    unfold markedStrongOptionalForestListing fullHitListing
    rw [weighted_subtype_sum_integer population
        (fun graph => Strong (expandedForest (optionalRootForest forest graph.val))) weight,
      weighted_subtype_sum_integer population
        (fun graph => AllHit events.elements (MarkedForestLeafRowHit graph)) weight]
    exact congrArg List.sum (List.map_congr_left (fun graph _ => by
      rw [propext (marked_optional_forest_strong_iff_rows vertices forest a b graph)]))
  exact original.trans sieve

end ReducibleFlow.Formal


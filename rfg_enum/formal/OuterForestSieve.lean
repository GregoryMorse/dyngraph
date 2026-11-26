module
public import WeightedSelectionSieve
public import WeightedInverseForests

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PredecessorEligible (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, UniquePredecessor E p v

theorem header_graph_has_eligible (vertices : FiniteListing V)
    (size : 2 ≤ vertices.elements.length) (graph : SomewhereStrongGraph V) :
    SomeHit vertices.elements (PredecessorEligible graph.val.val) := by
  obtain ⟨root, valid⟩ := graph.property
  obtain ⟨p, v, _, eligible⟩ := finite_hu_eligible vertices.elements vertices.complete
    (graph.val.property.1 root) (collapse_hu valid) (finite_listing_has_other vertices size root)
  exact ⟨v, vertices.complete v, p, eligible⟩

def selectedHeaderEvent (vertices : FiniteListing V) (selected : V → Prop)
    (graph : SelectedHeaderGraph V selected) :
    {graph : SomewhereStrongGraph V //
      SelectionHit vertices.elements (PredecessorEligible graph.val.val) selected} :=
  ⟨⟨⟨graph.val.val, graph.val.property.2.1, graph.val.property.1⟩, graph.property⟩,
    fun v _ chosen => graph.val.property.2.2 v chosen⟩

def selectedEventHeader (vertices : FiniteListing V) (selected : V → Prop)
    (graph : {graph : SomewhereStrongGraph V //
      SelectionHit vertices.elements (PredecessorEligible graph.val.val) selected}) :
    SelectedHeaderGraph V selected :=
  ⟨⟨graph.val.val.val, graph.val.val.property.2, graph.val.val.property.1,
      fun v chosen => graph.property v (vertices.complete v) chosen⟩, graph.val.property⟩

def selectedHeaderEventIso (vertices : FiniteListing V) (selected : V → Prop) :
    LabelIso {graph : SomewhereStrongGraph V //
      SelectionHit vertices.elements (PredecessorEligible graph.val.val) selected}
      (SelectedHeaderGraph V selected) where
  forward := selectedEventHeader vertices selected
  backward := selectedHeaderEvent vertices selected
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def unpointedHeaderMass (vertices : FiniteListing V) (capacity : V → Nat) : Nat :=
  ((somewhereStrongGraphListing vertices).elements.map
    (fun graph => graphMassWeight vertices capacity graph.val.val)).sum

noncomputable def selectedPredecessorMass (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) : Nat :=
  ((selectedHeaderGraphListing vertices selected).elements.map
    (fun graph => graphMassWeight vertices capacity graph.val.val)).sum

theorem selected_header_event_mass (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) :
    (((selectedEventListing (somewhereStrongGraphListing vertices) vertices
      (fun graph => PredecessorEligible graph.val.val) selected).elements.map
      (fun graph => (graphMassWeight vertices capacity graph.val.val.val : Int))).sum) =
      (selectedPredecessorMass vertices capacity selected : Int) := by
  rw [selectedPredecessorMass, ← sum_map_nat_cast]
  exact weighted_sum_relabel_integer _ _ (selectedHeaderEventIso vertices selected) _ _ (fun _ => rfl)

/-- The outer selected-predecessor inclusion-exclusion on the manuscript's
actual strong valid-header family, with its exact outdegree mass. -/
theorem unpointed_header_mass_outer_sieve (vertices : FiniteListing V) (capacity : V → Nat)
    (size : 2 ≤ vertices.elements.length) :
    (unpointedHeaderMass vertices capacity : Int) =
      ((predicateCandidates vertices.elements).map (fun selected =>
        (if selectionSize vertices.elements selected = 0 then 0 else
          AlternatingSign (selectionSize vertices.elements selected + 1)) *
        (selectedPredecessorMass vertices capacity selected : Int))).sum := by
  classical
  have union := weighted_selected_event_union (somewhereStrongGraphListing vertices) vertices
    (fun graph => PredecessorEligible graph.val.val)
    (fun graph => (graphMassWeight vertices capacity graph.val.val : Int))
  rw [weighted_subtype_sum_integer (somewhereStrongGraphListing vertices)
    (fun graph => SomeHit vertices.elements (PredecessorEligible graph.val.val))
    (fun graph => (graphMassWeight vertices capacity graph.val.val : Int))] at union
  have allHit : ((somewhereStrongGraphListing vertices).elements.map
      (fun graph => if SomeHit vertices.elements (PredecessorEligible graph.val.val) then
        (graphMassWeight vertices capacity graph.val.val : Int) else 0)).sum =
      (unpointedHeaderMass vertices capacity : Int) := by
    rw [unpointedHeaderMass, ← sum_map_nat_cast]
    exact congrArg List.sum (List.map_congr_left (fun graph _ =>
      if_pos (header_graph_has_eligible vertices size graph)))
  rw [allHit] at union
  exact union.trans (congrArg List.sum (List.map_congr_left (fun selected _ => by
    rw [selected_header_event_mass])))

/-- Each proper-set summand has the exact independently specified forest
interpretation. Full-set cycle terms are deliberately not replaced here. -/
theorem proper_selected_mass_forest (vertices : FiniteListing V) (capacity : V → Nat)
    (selected : V → Prop) (proper : ∃ root, ¬ selected root) :
    selectedPredecessorMass vertices capacity selected =
      ((headerInverseForestListing vertices selected proper).elements.map (fun data =>
        forcedParentWeight vertices capacity data.val.val.forest *
          graphMassWeight vertices capacity data.val.val.optional)).sum :=
  selected_header_inverse_forest_mass vertices capacity selected proper

end ReducibleFlow.Formal


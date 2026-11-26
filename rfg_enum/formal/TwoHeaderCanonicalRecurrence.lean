module
public import TwoHeaderMassRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def markedForestRetainedMass (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : ForestRoot forest → Nat :=
  retainedForestBlockMass vertices mass (resolveForestOwners forest vertices) (forestRowSources forest allowed)

theorem marked_forest_quotient_canonical_state (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest) (different : a ≠ b)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    markedForestQuotientMass vertices mass forest a b allowed =
      canonicalTwoHeaderMass (markedForestRetainedMass vertices mass forest allowed a)
        (markedForestRetainedMass vertices mass forest allowed b)
        ((ordinaryTwoMarkListing (subtypeListing vertices (fun v => ¬ selected v)) a b).elements.map
          (fun v => markedForestRetainedMass vertices mass forest allowed v.val)) :=
  arbitrary_two_header_canonical_state (subtypeListing vertices (fun v => ¬ selected v))
    (markedForestRetainedMass vertices mass forest allowed) a b different

noncomputable def markedCanonicalLeafTerm (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) : Nat :=
  forcedParentWeight vertices (fun v => 2 ^ mass v - 1) forest *
    (forestReturnWeight vertices mass forest allowed *
      canonicalTwoHeaderMass (markedForestRetainedMass vertices mass forest allowed a)
        (markedForestRetainedMass vertices mass forest allowed b)
        ((ordinaryTwoMarkListing (subtypeListing vertices (fun v => ¬ selected v)) a b).elements.map
          (fun v => markedForestRetainedMass vertices mass forest allowed v.val)))

theorem marked_forest_leaf_canonical_term (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest) (different : a ≠ b)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    markedForestLeafMassTerm vertices mass forest a b allowed =
      markedCanonicalLeafTerm vertices mass forest a b allowed := by
  unfold markedForestLeafMassTerm markedCanonicalLeafTerm
  rw [marked_forest_quotient_canonical_state vertices mass forest a b different allowed]

noncomputable def twoHeaderCanonicalSelectedTerm (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) : Int :=
  ((parentForestListing vertices (protectedSelection a b selected)
    ⟨a, protected_selection_first selected⟩).elements.map (fun forest =>
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (markedCanonicalLeafTerm vertices mass forest
            ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩ allowed : Int))).sum)).sum

theorem two_header_selected_canonical_term (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) (selected : OrdinaryTwoMark a b → Prop) :
    twoHeaderForestSelectedTerm vertices mass a b selected =
      twoHeaderCanonicalSelectedTerm vertices mass a b selected := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro forest _
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  rw [marked_forest_leaf_canonical_term vertices mass forest _ _
    (protected_quotient_marks_distinct different selected) allowed]

theorem two_header_canonical_inverse_forest_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((predicateCandidates (ordinaryTwoMarkListing vertices a b).elements).map (fun selected =>
          (if selectionSize (ordinaryTwoMarkListing vertices a b).elements selected = 0 then 0 else
            AlternatingSign (selectionSize (ordinaryTwoMarkListing vertices a b).elements selected + 1)) *
              twoHeaderCanonicalSelectedTerm vertices mass a b selected)).sum := by
  have recurrence := two_header_mass_inverse_forest_recurrence vertices mass a b different
  refine recurrence.trans ?_
  apply congrArg (fun value => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [two_header_selected_canonical_term vertices mass a b different selected]

theorem protected_canonical_state_fewer_vertices (vertices : FiniteListing V) (a b : V) (different : a ≠ b)
    (selected : OrdinaryTwoMark a b → Prop)
    (nonempty : selectionSize (ordinaryTwoMarkListing vertices a b).elements selected ≠ 0) :
    2 + (ordinaryTwoMarkListing
      (subtypeListing vertices (fun v => ¬ protectedSelection a b selected v))
      ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩).elements.length <
        vertices.elements.length := by
  have size := two_header_marked_size
    (subtypeListing vertices (fun v => ¬ protectedSelection a b selected v))
    ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩
    (protected_quotient_marks_distinct different selected)
  exact size ▸ protected_quotient_fewer_vertices vertices a b selected nonempty

theorem marked_canonical_state_total_bound (vertices : FiniteListing V) (mass : V → Nat)
    {selected : V → Prop} (forest : ParentForest V selected) (a b : ForestRoot forest) (different : a ≠ b)
    (allowed : {v // SelectedForestLeaf forest v} → Prop) :
    markedForestRetainedMass vertices mass forest allowed a +
      markedForestRetainedMass vertices mass forest allowed b +
      ((ordinaryTwoMarkListing (subtypeListing vertices (fun v => ¬ selected v)) a b).elements.map
        (fun v => markedForestRetainedMass vertices mass forest allowed v.val)).sum ≤
          (vertices.elements.map mass).sum := by
  have total := two_header_marked_mass_total (subtypeListing vertices (fun v => ¬ selected v))
    (markedForestRetainedMass vertices mass forest allowed) a b different
  exact total ▸ marked_quotient_mass_total_bound vertices mass forest allowed

end ReducibleFlow.Formal


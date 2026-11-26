module
public import MarkedForestMassExpansion
public import ProtectedBlockKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def protectedChosenLabels (a b : V) (selected : OrdinaryTwoMark a b → Prop) :
    LabelIso {v : V // protectedSelection a b selected v} {v : OrdinaryTwoMark a b // selected v} where
  forward := fun v =>
    ⟨⟨v.val, v.property.elim (fun ordinary _ => ordinary)⟩,
      v.property.elim (fun _ chosen => chosen)⟩
  backward := fun v => ⟨v.val.val, v.val.property, v.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem protected_selection_size (vertices : FiniteListing V) (a b : V)
    (selected : OrdinaryTwoMark a b → Prop) :
    selectionSize vertices.elements (protectedSelection a b selected) =
      selectionSize (ordinaryTwoMarkListing vertices a b).elements selected := by
  rw [← selection_size_listing, ← selection_size_listing]
  exact bijection_listing_length _ _ (protectedChosenLabels a b selected).forward
    (protectedChosenLabels a b selected).backward (protectedChosenLabels a b selected).left_inverse
    (protectedChosenLabels a b selected).right_inverse

theorem protected_quotient_vertex_count (vertices : FiniteListing V) (a b : V)
    (selected : OrdinaryTwoMark a b → Prop) :
    selectionSize (ordinaryTwoMarkListing vertices a b).elements selected +
      (subtypeListing vertices (fun v => ¬ protectedSelection a b selected v)).elements.length =
        vertices.elements.length := by
  have split := forest_root_count_split vertices (protectedSelection a b selected)
  rw [selection_size_listing, protected_selection_size] at split
  exact split

theorem protected_quotient_fewer_vertices (vertices : FiniteListing V) (a b : V)
    (selected : OrdinaryTwoMark a b → Prop)
    (nonempty : selectionSize (ordinaryTwoMarkListing vertices a b).elements selected ≠ 0) :
    (subtypeListing vertices (fun v => ¬ protectedSelection a b selected v)).elements.length <
      vertices.elements.length := by
  have split := protected_quotient_vertex_count vertices a b selected
  omega

theorem protected_quotient_marks_distinct {a b : V} (different : a ≠ b)
    (selected : OrdinaryTwoMark a b → Prop) :
    (⟨a, protected_selection_first selected⟩ : {v // ¬ protectedSelection a b selected v}) ≠
      ⟨b, protected_selection_second selected⟩ := fun same => different (congrArg Subtype.val same)

noncomputable def twoHeaderForestSelectedTerm (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) : Int :=
  ((parentForestListing vertices (protectedSelection a b selected)
    ⟨a, protected_selection_first selected⟩).elements.map (fun forest =>
      ((predicateCandidates (forestLeafListing vertices forest).elements).map (fun allowed =>
        AlternatingSign ((forestLeafListing vertices forest).elements.length -
          selectionSize (forestLeafListing vertices forest).elements allowed) *
          (markedForestLeafMassTerm vertices mass forest
            ⟨a, protected_selection_first selected⟩ ⟨b, protected_selection_second selected⟩ allowed : Int))).sum)).sum

theorem two_header_selected_forest_term (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (selected : OrdinaryTwoMark a b → Prop) :
    (twoHeaderSelectedMass vertices (fun v => 2 ^ mass v - 1) a b selected : Int) =
      twoHeaderForestSelectedTerm vertices mass a b selected :=
  selected_two_header_mass_forest_leaf_expansion vertices mass (protectedSelection a b selected) a b
    (protected_selection_first selected) (protected_selection_second selected)

/-- Exact inverse-forest recurrence on the actual two-header graph
mass. The forest/retained-set terms are not yet regrouped into sorted
partition kernels; that separate counting bridge remains necessary. -/
theorem two_header_mass_inverse_forest_recurrence (vertices : FiniteListing V) (mass : V → Nat)
    (a b : V) (different : a ≠ b) :
    (twoHeaderGraphMass vertices (fun v => 2 ^ mass v - 1) a b : Int) =
      (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) +
        ((predicateCandidates (ordinaryTwoMarkListing vertices a b).elements).map (fun selected =>
          (if selectionSize (ordinaryTwoMarkListing vertices a b).elements selected = 0 then 0 else
            AlternatingSign (selectionSize (ordinaryTwoMarkListing vertices a b).elements selected + 1)) *
              twoHeaderForestSelectedTerm vertices mass a b selected)).sum := by
  have sieve := two_header_mass_outer_sieve vertices (fun v => 2 ^ mass v - 1) a b different
  refine sieve.trans ?_
  apply congrArg (fun value => (twoRootTerminalMass vertices (fun v => 2 ^ mass v - 1) a b : Int) + value)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [two_header_selected_forest_term]

end ReducibleFlow.Formal


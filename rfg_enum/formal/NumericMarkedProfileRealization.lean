module
public import ActualPermutationNumericProfiles
public import EquivariantMarkedInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The arguments retain the manuscript order (unmarked, marked).
The marked carrier comes first in the disjoint sum to match predicate splitting. -/
abbrev NumericMarkedProfileVertex (unmarked marked : NumericCycleProfile) :=
  Sum (NumericCycleProfileVertex marked) (NumericCycleProfileVertex unmarked)

noncomputable def numericMarkedProfileVertexListing (unmarked marked : NumericCycleProfile) :
    FiniteListing (NumericMarkedProfileVertex unmarked marked) :=
  sumListing (numericCycleProfileVertexListing marked) (numericCycleProfileVertexListing unmarked)

def numericMarkedProfilePermutation (unmarked marked : NumericCycleProfile) :
    LabelIso (NumericMarkedProfileVertex unmarked marked) (NumericMarkedProfileVertex unmarked marked) :=
  (numericCycleProfilePermutation marked).sum (numericCycleProfilePermutation unmarked)

def numericMarkedProfileMarks (unmarked marked : NumericCycleProfile) :
    InvariantPredicate (numericMarkedProfilePermutation unmarked marked) :=
  ⟨(fun vertex => match vertex with | .inl _ => True | .inr _ => False), by
    intro vertex
    cases vertex <;> exact Iff.rfl⟩

theorem numeric_marked_profile_vertex_weight (unmarked marked : NumericCycleProfile) :
    (numericMarkedProfileVertexListing unmarked marked).elements.length =
      numericCycleProfileWeight unmarked + numericCycleProfileWeight marked := by
  simp only [numericMarkedProfileVertexListing, sumListing, List.length_append, List.length_map,
    numeric_cycle_profile_vertex_weight]
  exact Nat.add_comm _ _

def numericMarkedProfileMarkedLabels (unmarked marked : NumericCycleProfile) :
    LabelIso {v : NumericMarkedProfileVertex unmarked marked // (numericMarkedProfileMarks unmarked marked).val v}
      (NumericCycleProfileVertex marked) where
  forward := fun value => match value with
    | ⟨.inl vertex, _⟩ => vertex
    | ⟨.inr _, impossible⟩ => False.elim impossible
  backward := fun vertex => ⟨.inl vertex, True.intro⟩
  left_inverse := by
    rintro ⟨vertex, selected⟩
    cases vertex with
    | inl _ => rfl
    | inr _ => exact False.elim selected
  right_inverse := fun _ => rfl

def numericMarkedProfileUnmarkedLabels (unmarked marked : NumericCycleProfile) :
    LabelIso {v : NumericMarkedProfileVertex unmarked marked // ¬ (numericMarkedProfileMarks unmarked marked).val v}
      (NumericCycleProfileVertex unmarked) where
  forward := fun value => match value with
    | ⟨.inl _, impossible⟩ => False.elim (impossible True.intro)
    | ⟨.inr vertex, _⟩ => vertex
  backward := fun vertex => ⟨.inr vertex, fun impossible => impossible⟩
  left_inverse := by
    rintro ⟨vertex, missing⟩
    cases vertex with
    | inl _ => exact False.elim (missing True.intro)
    | inr _ => rfl
  right_inverse := fun _ => rfl

theorem numeric_marked_profile_marked_labels_commutes (unmarked marked : NumericCycleProfile)
    (vertex : {v : NumericMarkedProfileVertex unmarked marked // (numericMarkedProfileMarks unmarked marked).val v}) :
    (numericMarkedProfileMarkedLabels unmarked marked).forward
        ((invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
          (numericMarkedProfileMarks unmarked marked)).forward vertex) =
      (numericCycleProfilePermutation marked).forward ((numericMarkedProfileMarkedLabels unmarked marked).forward vertex) := by
  rcases vertex with ⟨vertex, selected⟩
  cases vertex with
  | inl _ => rfl
  | inr _ => exact False.elim selected

theorem numeric_marked_profile_unmarked_labels_commutes (unmarked marked : NumericCycleProfile)
    (vertex : {v : NumericMarkedProfileVertex unmarked marked // ¬ (numericMarkedProfileMarks unmarked marked).val v}) :
    (numericMarkedProfileUnmarkedLabels unmarked marked).forward
        ((invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
          (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked)
            (numericMarkedProfileMarks unmarked marked))).forward vertex) =
      (numericCycleProfilePermutation unmarked).forward ((numericMarkedProfileUnmarkedLabels unmarked marked).forward vertex) := by
  rcases vertex with ⟨vertex, missing⟩
  cases vertex with
  | inl _ => exact False.elim (missing True.intro)
  | inr _ => rfl

theorem numeric_marked_profile_marked_inventory (unmarked marked : NumericCycleProfile) :
    PermutationOrbitInventory
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfileMarks unmarked marked).val)
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked)) =
        marked.multiplicity :=
  (permutation_orbit_inventory_relabel
    (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfileMarks unmarked marked).val)
    (numericCycleProfileVertexListing marked) (numericMarkedProfileMarkedLabels unmarked marked)
    (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked))
    (numericCycleProfilePermutation marked) (numeric_marked_profile_marked_labels_commutes unmarked marked)).trans
      (numeric_cycle_profile_permutation_inventory marked)

theorem numeric_marked_profile_unmarked_inventory (unmarked marked : NumericCycleProfile) :
    PermutationOrbitInventory
      (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun v => ¬ (numericMarkedProfileMarks unmarked marked).val v))
      (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
        (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked))) =
        unmarked.multiplicity :=
  (permutation_orbit_inventory_relabel
    (subtypeListing (numericMarkedProfileVertexListing unmarked marked) (fun v => ¬ (numericMarkedProfileMarks unmarked marked).val v))
    (numericCycleProfileVertexListing unmarked) (numericMarkedProfileUnmarkedLabels unmarked marked)
    (invariantSubsetPermutation (numericMarkedProfilePermutation unmarked marked)
      (complementInvariantPredicate (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked)))
    (numericCycleProfilePermutation unmarked) (numeric_marked_profile_unmarked_labels_commutes unmarked marked)).trans
      (numeric_cycle_profile_permutation_inventory unmarked)

end ReducibleFlow.Formal


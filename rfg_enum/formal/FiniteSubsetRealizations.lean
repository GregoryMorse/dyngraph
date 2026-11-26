module
public import SubsetCounting
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem binomial_positive_iff_bounded (n k : Nat) : 0 < Binomial n k ↔ k ≤ n := by
  induction n generalizing k with
  | zero => cases k <;> simp [Binomial]
  | succ n ih =>
    cases k with
    | zero => simp [binomial_zero_column]
    | succ k =>
      have first := ih k
      have second := ih (k + 1)
      change 0 < Binomial n k + Binomial n (k + 1) ↔ k + 1 ≤ n + 1
      omega

/-- Every bounded subset size has a literal realization, including zero
and the full set; it is not an extra feasibility hypothesis. -/
theorem finite_subset_size_realized (vertices : FiniteListing V) (k : Nat) (bounded : k ≤ vertices.elements.length) :
    ∃ selected : V → Prop, selectionSize vertices.elements selected = k := by
  have counted := finite_subset_size_count vertices k
  rw [cardinality_from_listing _ (subsetSizeListing vertices k)] at counted
  have positive : 0 < (subsetSizeListing vertices k).elements.length := by
    rw [counted]
    exact (binomial_positive_iff_bounded vertices.elements.length k).mpr bounded
  cases entries : (subsetSizeListing vertices k).elements with
  | nil => rw [entries] at positive; cases positive
  | cons selected rest => exact ⟨selected.val, selected.property⟩

noncomputable def finiteSubsetSizeRealization (vertices : FiniteListing V) (k : Nat)
    (bounded : k ≤ vertices.elements.length) :
    {selected : V → Prop // selectionSize vertices.elements selected = k} :=
  ⟨Classical.choose (finite_subset_size_realized vertices k bounded),
    Classical.choose_spec (finite_subset_size_realized vertices k bounded)⟩

end ReducibleFlow.Formal



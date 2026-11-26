module
public import SingleRootFocusCounting
public import ExponentialAssemblyBridge
public import FormalConeComposition

@[expose] public section

namespace ReducibleFlow.Formal

open Classical

universe u
variable {V : Type u}

/-- Grafting a new root doubles the forest decoration count, except for
the single-component forests whose new root has only one child. -/
theorem weighted_graft_single_component_balance (vertices : FiniteListing V)
    (nonempty : Nonempty V) :
    weightedFocusTreeCount (sumListing unitListing vertices) (Sum.inl ()) +
      FocusTreeNumber vertices.elements.length =
        2 * finiteCardinality ⟨focusAssemblyListing vertices⟩ := by
  rw [weighted_grafted_tree_sum, ← non_two_root_focus_weighted_count vertices nonempty,
    focus_assembly_direct_sum, ← sum_map_add_weights]
  have changed : ((forestListing vertices).elements.map (fun forest =>
      finiteCardinality ⟨forestDirectListing vertices forest⟩ *
        (if FocusHasTwoRoots forest then 2 else 1) +
      (if ¬ FocusHasTwoRoots forest then finiteCardinality ⟨forestDirectListing vertices forest⟩ else 0))).sum =
    ((forestListing vertices).elements.map (fun forest =>
      2 * finiteCardinality ⟨forestDirectListing vertices forest⟩)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro forest _
    by_cases two : FocusHasTwoRoots forest <;> simp only [two, not_true_eq_false,
      not_false_eq_true, if_true, if_false, Nat.add_zero, Nat.mul_one, Nat.one_mul,
      Nat.mul_comm] <;> omega
  exact changed.trans (sum_map_mul_left_nat _ _ _)

theorem weighted_graft_empty_count (vertices : FiniteListing V) (empty : ∀ _v : V, False) :
    weightedFocusTreeCount (sumListing unitListing vertices) (Sum.inl ()) = 1 := by
  rw [weighted_grafted_tree_sum]
  have changed : ((forestListing vertices).elements.map (fun forest =>
      finiteCardinality ⟨forestDirectListing vertices forest⟩ *
        (if FocusHasTwoRoots forest then 2 else 1))).sum =
    ((forestListing vertices).elements.map (fun forest =>
      finiteCardinality ⟨forestDirectListing vertices forest⟩)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro forest _
    have notTwo : ¬ FocusHasTwoRoots forest := fun ⟨d, _, _⟩ => empty d
    simp only [if_neg notTwo, Nat.mul_one]
  exact changed.trans ((focus_assembly_direct_sum vertices).symm.trans
    (focus_assembly_count_empty vertices empty))

theorem pointed_grafted_tree_number (n : Nat) :
    FocusTreeNumber (n + 1) = (n + 1) *
      weightedFocusTreeCount (sumListing unitListing (finListing n)) (Sum.inl ()) := by
  have counted := weighted_focus_pointed_tree_by_size
    (sumListing unitListing (finListing n)) (Sum.inl ())
  have size : (sumListing unitListing (finListing n)).elements.length = n + 1 := by
    simp [sumListing, unitListing, fin_listing_length]
  simpa only [size] using counted.symm

/-- The rooted-tree equation, on the actual finite graph families, in
factorial-scaled coefficients. The empty forest contributes the constant 1. -/
theorem focus_tree_number_equation (n : Nat) :
    (FocusTreeNumber (n + 1) : Int) = (n + 1 : Nat) *
      (2 * (FocusTopNumber n : Int) - exponentialSeriesOne n - (FocusTreeNumber n : Int)) := by
  rw [pointed_grafted_tree_number, Int.natCast_mul]
  apply congrArg (fun value : Int => (n + 1 : Nat) * value)
  cases n with
  | zero =>
    rw [weighted_graft_empty_count (finListing 0) (fun v => Fin.elim0 v),
      focus_top_number_zero, FocusTreeNumber]
    rfl
  | succ n =>
    have balance := weighted_graft_single_component_balance (finListing (n + 1))
      ⟨⟨0, by omega⟩⟩
    rw [fin_listing_length] at balance
    change _ + FocusTreeNumber (n + 1) = 2 * FocusTopNumber (n + 1) at balance
    have cast := congrArg (fun value : Nat => (value : Int)) balance
    simp only [Int.natCast_add, Int.natCast_mul] at cast
    simp only [exponentialSeriesOne, Nat.succ_ne_zero, if_false]
    omega

noncomputable def focusTreeSeries : IntegerSeries := fun n => (FocusTreeNumber n : Int)

theorem focus_tree_series_zero : focusTreeSeries 0 = 0 := rfl

theorem focus_forest_series_as_exp : focusForestSeries = exponentialSeriesExp focusTreeSeries := by
  funext n
  exact focus_forest_series_exponential n

theorem focus_tree_series_equation (n : Nat) :
    focusTreeSeries (n + 1) = (n + 1 : Nat) *
      (2 * exponentialSeriesExp focusTreeSeries n - exponentialSeriesOne n - focusTreeSeries n) := by
  have equation := focus_tree_number_equation n
  rw [focus_forest_series_exponential] at equation
  exact equation

end ReducibleFlow.Formal


module
public import MarkedAssemblyPopulationBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

theorem integer_weight_sum_magnitude_bound {A : Type u} (labels : List A) (weight : A → Int) (limit : Nat)
    (bounded : ∀ value, value ∈ labels → (weight value).natAbs ≤ limit) :
    ((labels.map weight).sum).natAbs ≤ labels.length * limit := by
  induction labels with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Int.natAbs_zero, Nat.zero_mul, Nat.le_refl]
  | cons first rest ih =>
    have tail := ih (fun value member => bounded value (List.mem_cons.mpr (Or.inr member)))
    have head := bounded first List.mem_cons_self
    have triangle := Int.natAbs_add_le (weight first) ((rest.map weight).sum)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem integer_prefix_sum_magnitude_bound (n : Nat) (weight : Nat → Int) (limit : Nat)
    (bounded : ∀ value, value < n → (weight value).natAbs ≤ limit) :
    (IntPrefixSum n weight).natAbs ≤ n * limit := by
  have bound := integer_weight_sum_magnitude_bound (finListing n).elements (fun value => weight value.val) limit
    (fun value _ => bounded value.val value.isLt)
  rw [fin_listing_length] at bound
  exact bound

theorem integer_product_power_magnitude_bound (first second : Int) (firstExponent secondExponent : Nat)
    (firstBound : first.natAbs ≤ 2 ^ firstExponent) (secondBound : second.natAbs ≤ 2 ^ secondExponent) :
    (first * second).natAbs ≤ 2 ^ (firstExponent + secondExponent) := by
  rw [Int.natAbs_mul, Nat.pow_add]
  exact Nat.mul_le_mul firstBound secondBound

theorem natural_le_power_two (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have positive : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [Nat.pow_succ]
    omega

theorem width_le_square_power_two (width : Nat) (positive : 1 ≤ width) : width ≤ 2 ^ (width * width) := by
  have square : width ≤ width * width := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left width positive
  exact Nat.le_trans (natural_le_power_two width) (Nat.pow_le_pow_of_le (by omega) square)

theorem binomial_power_two_bound (n k : Nat) : Binomial n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero => cases k <;> simp [Binomial]
  | succ n ih =>
    cases k with
    | zero =>
      rw [binomial_zero_column]
      exact Nat.one_le_two_pow
    | succ k =>
      have first := ih k
      have second := ih (k + 1)
      rw [Binomial, Nat.pow_succ]
      omega

theorem graph_family_population_bound {V : Type u} (vertices : FiniteListing V)
    (property : (V → V → Prop) → Prop) :
    finiteCardinality (graph_family_finite vertices property) ≤ 2 ^ (vertices.elements.length * vertices.elements.length) := by
  have inject := cardinality_injection (graph_family_finite vertices property)
    ⟨headerCrossListing vertices vertices⟩ Subtype.val (fun _ _ same => Subtype.ext same)
  rw [header_cross_predicate_count vertices vertices] at inject
  exact inject

theorem simple_labeled_population_bound {V : Type u} (vertices : FiniteListing V)
    (property : (V → V → Prop) → Prop) :
    simpleLabeledCount vertices property ≤ 2 ^ (vertices.elements.length * vertices.elements.length) :=
  graph_family_population_bound vertices (fun edges => Loopless edges ∧ property edges)

theorem strong_root_number_population_bound (n : Nat) : StrongRootNumber n ≤ 2 ^ (n * n) := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have bound := graph_family_population_bound (finListing (n + 1))
      (fun edges => Strong edges ∧ Loopless edges ∧ T1T2Collapse edges (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)))
    rw [fin_listing_length] at bound
    exact bound

end ReducibleFlow.Formal


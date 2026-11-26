module
public import StrongOrdinaryMobiusTrace
public import RationalPolynomialScatter

@[expose] public section

/-! Full literal i=1..N-1, k=1..(N-1)//i additive divisor scatter.
Every write/zero/default and exact product target is retained. -/
namespace ReducibleFlow.Formal

def ordinaryDivisorScatterPairs (bound : Nat) : List (Nat × Nat) :=
  (List.range' 1 bound).flatMap (fun i => (List.range' 1 (bound / i)).map (fun k => (i, k)))

def ordinaryDivisorScatter (bound : Nat) (coefficient : Nat → Int) (content : RationalPolynomial) : RationalPolynomial :=
  (List.range' 1 bound).foldl (fun stored i =>
    (List.range' 1 (bound / i)).foldl (fun cells k =>
      rationalPolynomialAddAt cells (k * i) (mkRat (coefficient i) i * rationalPolynomialRead content k)) stored)
    (rationalPolynomialZero bound)

def rationalDivisorTrace (coefficient : Nat → Int) (content : RationalSeries) (n : Nat) : Rat :=
  ((List.finRange n).map (fun i => if n % (i.val + 1) = 0 then
    mkRat (coefficient (i.val + 1)) (i.val + 1) * content (n / (i.val + 1)) else 0)).sum

theorem ordinary_divisor_scatter_actual_accumulate (bound : Nat) (coefficient : Nat → Int) (content : RationalPolynomial) :
    ordinaryDivisorScatter bound coefficient content =
      rationalPolynomialAccumulate (ordinaryDivisorScatterPairs bound) (fun pair => pair.2 * pair.1)
        (fun pair => mkRat (coefficient pair.1) pair.1 * rationalPolynomialRead content pair.2)
        (rationalPolynomialZero bound) := by
  unfold ordinaryDivisorScatter ordinaryDivisorScatterPairs rationalPolynomialAccumulate
  rw [List.foldl_flatMap]
  congr 1
  funext stored i
  rw [List.foldl_map]

theorem ordinary_divisor_scatter_pair_bounds (bound : Nat) (pair : Nat × Nat)
    (member : pair ∈ ordinaryDivisorScatterPairs bound) :
    0 < pair.1 ∧ pair.1 ≤ bound ∧ 0 < pair.2 ∧ pair.2 ≤ bound ∧ pair.2 * pair.1 ≤ bound := by
  obtain ⟨i, iMember, inner⟩ := List.mem_flatMap.mp member
  obtain ⟨k, kMember, same⟩ := List.mem_map.mp inner
  subst pair
  have iRange := List.mem_range'.mp iMember
  have kRange := List.mem_range'.mp kMember
  have product := (Nat.le_div_iff_mul_le (show 0 < i by omega)).mp (show k ≤ bound / i by omega)
  have size := Nat.div_le_self bound i
  change 0 < i ∧ i ≤ bound ∧ 0 < k ∧ k ≤ bound ∧ k * i ≤ bound
  omega

theorem ordinary_divisor_scatter_inner_sum (bound n d : Nat) (positive : 0 < d) (bounded : n ≤ bound)
    (weight : Nat → Rat) :
    ((List.range' 1 (bound / d)).map (fun k => if n = k * d then weight k else 0)).sum =
      if 0 < n ∧ n % d = 0 then weight (n / d) else 0 := by
  rw [List.range'_eq_map_range, List.map_map]
  simp only [Function.comp_def]
  by_cases valid : 0 < n ∧ n % d = 0
  · rw [ite_eq_left valid]
    have product := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero valid.2)
    have quotient : 0 < n / d := by
      apply Nat.pos_of_ne_zero
      intro zero
      rw [zero, Nat.zero_mul] at product
      omega
    have index : n / d - 1 < bound / d := by
      have monotone : n / d ≤ bound / d := Nat.div_le_div_right bounded
      omega
    have terms : ∀ k ∈ List.range (bound / d),
        (if n = (1 + k) * d then weight (1 + k) else 0) =
        (if n / d - 1 = k then weight (n / d) else 0) := by
      intro k _
      by_cases same : n = (1 + k) * d
      · have divided : n / d = 1 + k := by rw [same, Nat.mul_div_cancel _ positive]
        rw [ite_eq_left same, ite_eq_left (by omega), divided]
      · have different : n / d - 1 ≠ k := by
          intro hit
          have reconstruct : 1 + k = n / d := by omega
          rw [reconstruct] at same
          exact same product.symm
        rw [ite_eq_right same, ite_eq_right different]
    rw [List.map_congr_left terms]
    exact rational_range_single _ _ index _
  · rw [ite_eq_right valid]
    have terms : ∀ k ∈ List.range (bound / d),
        (if n = (1 + k) * d then weight (1 + k) else 0) = (0 : Rat) := by
      intro k _
      apply ite_eq_right
      intro same
      have divided : n / d = 1 + k := by rw [same, Nat.mul_div_cancel _ positive]
      have productPositive := Nat.mul_pos (show 0 < 1 + k by omega) positive
      have divides : n % d = 0 := by rw [same, Nat.mul_mod_left]
      exact valid ⟨by omega, divides⟩
    exact (congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_rational _)

theorem ordinary_divisor_scatter_outer_sum (bound n : Nat) (bounded : n ≤ bound)
    (coefficient : Nat → Int) (content : RationalSeries) :
    ((List.range' 1 bound).map (fun i => if 0 < n ∧ n % i = 0 then
      mkRat (coefficient i) i * content (n / i) else 0)).sum = rationalDivisorTrace coefficient content n := by
  induction bound generalizing n with
  | zero =>
    have zero : n = 0 := by omega
    subst n
    rfl
  | succ bound ih =>
    by_cases last : n = bound + 1
    · subst n
      rw [List.range'_eq_map_range, List.map_map, rational_range_fin_sum]
      unfold rationalDivisorTrace
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, show 1 + i.val = i.val + 1 from by omega,
        show 0 < bound + 1 from by omega, true_and]
    · rw [List.range'_1_concat, List.map_append, List.sum_append]
      have absent : ¬ (0 < n ∧ n % (bound + 1) = 0) := by
        intro hit
        have lower := Nat.le_of_dvd hit.1 (Nat.dvd_of_mod_eq_zero hit.2)
        omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_comm 1,
        absent, ite_false, Rat.add_zero]
      exact ih n (by omega)

theorem ordinary_divisor_scatter_whole_models (bound : Nat) (coefficient : Nat → Int) (content : RationalPolynomial)
    (series : RationalSeries) (model : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (ordinaryDivisorScatter bound coefficient content) (rationalDivisorTrace coefficient series) := by
  rw [ordinary_divisor_scatter_actual_accumulate]
  constructor
  · rw [rational_polynomial_accumulate_length]
    exact (rational_polynomial_zero_models bound).1
  · intro n bounded
    rw [rational_polynomial_accumulate_read _ _ _ _ _ (by rw [(rational_polynomial_zero_models bound).1]; omega),
      (rational_polynomial_zero_models bound).2 n bounded, Rat.zero_add]
    have terms : ∀ pair ∈ ordinaryDivisorScatterPairs bound,
        (if n = pair.2 * pair.1 then mkRat (coefficient pair.1) pair.1 * rationalPolynomialRead content pair.2 else 0) =
        (if n = pair.2 * pair.1 then mkRat (coefficient pair.1) pair.1 * series pair.2 else 0) := by
      intro pair member
      rw [model.2 pair.2 (ordinary_divisor_scatter_pair_bounds bound pair member).2.2.2.1]
    rw [List.map_congr_left terms]
    unfold ordinaryDivisorScatterPairs
    rw [List.map_flatMap, rational_sum_flat_map]
    simp only [List.map_map, Function.comp_def]
    have rows : ∀ i ∈ List.range' 1 bound,
        ((List.range' 1 (bound / i)).map (fun k => if n = k * i then mkRat (coefficient i) i * series k else 0)).sum =
          if 0 < n ∧ n % i = 0 then mkRat (coefficient i) i * series (n / i) else 0 := by
      intro i member
      have lower := List.mem_range'.mp member
      exact ordinary_divisor_scatter_inner_sum bound n i (by omega) bounded _
    rw [List.map_congr_left rows]
    exact ordinary_divisor_scatter_outer_sum bound n bounded coefficient series

end ReducibleFlow.Formal


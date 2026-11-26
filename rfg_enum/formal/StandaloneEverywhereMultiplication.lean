module
public import RationalPolynomialScatter

@[expose] public section

/-! The full, guarded Cauchy multiplication in the supplied standalone
everywhere PROGRAM: both `_wtop_table.mul` and `flat_return_closed.mulser`
visit k=0,...,N-i. Neither operand needs a zero constant coefficient. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereMulRow (bound i : Nat) (first second values : RationalPolynomial) :
    RationalPolynomial :=
  if rationalPolynomialRead first i = 0 then values else
    (List.range (bound + 1 - i)).foldl (fun stored k =>
      if rationalPolynomialRead second k = 0 then stored else
        rationalPolynomialAddAt stored (i + k)
          (rationalPolynomialRead first i * rationalPolynomialRead second k)) values

theorem standalone_everywhere_mul_row_accumulate (bound i : Nat)
    (first second values : RationalPolynomial) :
    standaloneEverywhereMulRow bound i first second values =
      rationalPolynomialAccumulate (List.range (bound + 1 - i)) (fun k => i + k)
        (fun k => rationalPolynomialRead first i * rationalPolynomialRead second k) values := by
  unfold standaloneEverywhereMulRow
  by_cases zero : rationalPolynomialRead first i = 0
  · rw [ite_eq_left zero]
    simp only [zero, Rat.zero_mul, rational_polynomial_accumulate_zero]
  · rw [ite_eq_right zero]
    unfold rationalPolynomialAccumulate
    have step : (fun stored k =>
        if rationalPolynomialRead second k = 0 then stored else
          rationalPolynomialAddAt stored (i + k)
            (rationalPolynomialRead first i * rationalPolynomialRead second k)) =
        (fun stored k => rationalPolynomialAddAt stored (i + k)
          (rationalPolynomialRead first i * rationalPolynomialRead second k)) := by
      funext stored k
      by_cases empty : rationalPolynomialRead second k = 0
      · simp only [empty, ite_true, Rat.mul_zero, rational_polynomial_add_zero]
      · rw [ite_eq_right empty]
    rw [step]

def standaloneEverywhereMul (bound : Nat) (first second : RationalPolynomial) :
    RationalPolynomial :=
  (List.range (bound + 1)).foldl
    (fun stored i => standaloneEverywhereMulRow bound i first second stored)
    (rationalPolynomialZero bound)

def standaloneEverywhereMulPairs (bound : Nat) : List (Nat × Nat) :=
  (List.range (bound + 1)).flatMap (fun i =>
    (List.range (bound + 1 - i)).map (fun k => (i, k)))

theorem standalone_everywhere_mul_as_accumulate (bound : Nat)
    (first second : RationalPolynomial) :
    standaloneEverywhereMul bound first second =
      rationalPolynomialAccumulate (standaloneEverywhereMulPairs bound)
        (fun pair => pair.1 + pair.2)
        (fun pair => rationalPolynomialRead first pair.1 * rationalPolynomialRead second pair.2)
        (rationalPolynomialZero bound) := by
  unfold standaloneEverywhereMul standaloneEverywhereMulPairs rationalPolynomialAccumulate
  rw [List.foldl_flatMap]
  congr 1
  funext stored i
  rw [standalone_everywhere_mul_row_accumulate]
  simp only [rationalPolynomialAccumulate, List.foldl_map]

theorem standalone_everywhere_mul_inner_sum (bound n i : Nat) (bounded : n ≤ bound)
    (first second : RationalSeries) :
    ((List.range (bound + 1 - i)).map
      (fun k => if n = i + k then first i * second k else 0)).sum =
        if i ≤ n then first i * second (n - i) else 0 := by
  by_cases smaller : i ≤ n
  · rw [ite_eq_left smaller]
    have index : n - i < bound + 1 - i := by omega
    have terms : ∀ k ∈ List.range (bound + 1 - i),
        (if n = i + k then first i * second k else 0) =
          (if n - i = k then first i * second (n - i) else 0) := by
      intro k _
      by_cases same : n = i + k
      · have pos : n - i = k := by omega
        rw [ite_eq_left same, ite_eq_left pos, pos]
      · have different : n - i ≠ k := by omega
        simp only [same, different, ite_false]
    rw [List.map_congr_left terms]
    exact rational_range_single _ _ index _
  · rw [ite_eq_right smaller]
    have terms : ∀ k ∈ List.range (bound + 1 - i),
        (if n = i + k then first i * second k else 0) = (0 : Rat) := by
      intro k _
      rw [ite_eq_right (by omega)]
    exact (congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_rational _)

theorem standalone_everywhere_mul_outer_sum (bound n : Nat) (bounded : n ≤ bound)
    (first second : RationalSeries) :
    ((List.range (bound + 1)).map
      (fun i => if i ≤ n then first i * second (n - i) else 0)).sum =
        rationalSeriesProduct first second n := by
  induction bound generalizing n with
  | zero =>
    have same : n = 0 := by omega
    subst n
    rfl
  | succ bound ih =>
    by_cases same : n = bound + 1
    · subst n
      unfold rationalSeriesProduct
      rw [← rational_range_fin_sum (bound + 1 + 1)
        (fun i => first i * second (bound + 1 - i))]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i member
      have small := List.mem_range.mp member
      rw [ite_eq_left (by omega)]
    · rw [List.range_succ, List.map_append, List.sum_append]
      have last : ¬ bound + 1 ≤ n := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, last,
        ite_false, Rat.add_zero]
      exact ih n (by omega)

theorem standalone_everywhere_mul_models (bound : Nat)
    (first second : RationalPolynomial) (left right : RationalSeries)
    (leftModel : RationalPolynomialModels bound first left)
    (rightModel : RationalPolynomialModels bound second right) :
    RationalPolynomialModels bound (standaloneEverywhereMul bound first second)
      (rationalSeriesProduct left right) := by
  rw [standalone_everywhere_mul_as_accumulate]
  constructor
  · rw [rational_polynomial_accumulate_length]
    exact (rational_polynomial_zero_models bound).1
  · intro n bounded
    rw [rational_polynomial_accumulate_read _ _ _ _ _
      (by rw [(rational_polynomial_zero_models bound).1]; omega),
      (rational_polynomial_zero_models bound).2 n bounded, Rat.zero_add]
    unfold standaloneEverywhereMulPairs
    rw [List.map_flatMap, rational_sum_flat_map]
    simp only [List.map_map, Function.comp_def]
    have rows : ∀ i ∈ List.range (bound + 1),
        ((List.range (bound + 1 - i)).map (fun k =>
          if n = i + k then rationalPolynomialRead first i * rationalPolynomialRead second k else 0)).sum =
          if i ≤ n then left i * right (n - i) else 0 := by
      intro i member
      have iBound : i ≤ bound := by have := List.mem_range.mp member; omega
      have terms : ∀ k ∈ List.range (bound + 1 - i),
          (if n = i + k then rationalPolynomialRead first i * rationalPolynomialRead second k else 0) =
          (if n = i + k then left i * right k else 0) := by
        intro k member
        have kBound : k ≤ bound := by have := List.mem_range.mp member; omega
        rw [leftModel.2 i iBound, rightModel.2 k kBound]
      rw [List.map_congr_left terms]
      exact standalone_everywhere_mul_inner_sum bound n i bounded left right
    rw [List.map_congr_left rows]
    exact standalone_everywhere_mul_outer_sum bound n bounded left right

end ReducibleFlow.Formal


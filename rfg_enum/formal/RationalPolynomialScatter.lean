module
public import RationalPolynomialVectors

@[expose] public section

/-! The actual previous-power times zero-constant-content multiplication.
The positive child index, triangular bounds, two source zero guards and
additive writes are retained. -/
namespace ReducibleFlow.Formal

universe u

theorem rational_polynomial_accumulate_zero {A : Type u} (labels : List A)
    (target : A → Nat) (values : RationalPolynomial) :
    rationalPolynomialAccumulate labels target (fun _ => 0) values = values := by
  induction labels generalizing values with
  | nil => rfl
  | cons label labels ih =>
    change rationalPolynomialAccumulate labels target (fun _ => 0)
      (rationalPolynomialAddAt values (target label) 0) = values
    rw [rational_polynomial_add_zero, ih]

def rationalPolynomialScatterRow (bound i : Nat) (first second : RationalPolynomial)
    (values : RationalPolynomial) : RationalPolynomial :=
  if rationalPolynomialRead first i = 0 then values else
    (List.range (bound - i)).foldl (fun stored k =>
      if rationalPolynomialRead second (k + 1) = 0 then stored else
        rationalPolynomialAddAt stored (i + (k + 1))
          (rationalPolynomialRead first i * rationalPolynomialRead second (k + 1))) values

theorem rational_polynomial_scatter_row_accumulate (bound i : Nat)
    (first second values : RationalPolynomial) :
    rationalPolynomialScatterRow bound i first second values =
      rationalPolynomialAccumulate (List.range (bound - i)) (fun k => i + (k + 1))
        (fun k => rationalPolynomialRead first i * rationalPolynomialRead second (k + 1)) values := by
  unfold rationalPolynomialScatterRow
  by_cases zero : rationalPolynomialRead first i = 0
  · rw [ite_eq_left zero]
    simp only [zero, Rat.zero_mul, rational_polynomial_accumulate_zero]
  · rw [ite_eq_right zero]
    unfold rationalPolynomialAccumulate
    have step : (fun stored k =>
        if rationalPolynomialRead second (k + 1) = 0 then stored else
          rationalPolynomialAddAt stored (i + (k + 1))
            (rationalPolynomialRead first i * rationalPolynomialRead second (k + 1))) =
        (fun stored k => rationalPolynomialAddAt stored (i + (k + 1))
          (rationalPolynomialRead first i * rationalPolynomialRead second (k + 1))) := by
      funext stored k
      by_cases empty : rationalPolynomialRead second (k + 1) = 0
      · simp only [empty, ite_true, Rat.mul_zero, rational_polynomial_add_zero]
      · rw [ite_eq_right empty]
    rw [step]

def rationalPolynomialScatter (bound : Nat) (first second : RationalPolynomial) : RationalPolynomial :=
  (List.range (bound + 1)).foldl
    (fun stored i => rationalPolynomialScatterRow bound i first second stored)
    (rationalPolynomialZero bound)

def rationalPolynomialScatterPairs (bound : Nat) : List (Nat × Nat) :=
  (List.range (bound + 1)).flatMap (fun i =>
    (List.range (bound - i)).map (fun k => (i, k + 1)))

theorem rational_polynomial_scatter_as_accumulate (bound : Nat)
    (first second : RationalPolynomial) :
    rationalPolynomialScatter bound first second =
      rationalPolynomialAccumulate (rationalPolynomialScatterPairs bound)
        (fun pair => pair.1 + pair.2)
        (fun pair => rationalPolynomialRead first pair.1 * rationalPolynomialRead second pair.2)
        (rationalPolynomialZero bound) := by
  unfold rationalPolynomialScatter rationalPolynomialScatterPairs rationalPolynomialAccumulate
  rw [List.foldl_flatMap]
  congr 1
  funext stored i
  rw [rational_polynomial_scatter_row_accumulate]
  simp only [rationalPolynomialAccumulate, List.foldl_map]

theorem rational_sum_flat_map {A : Type u} (labels : List A) (parts : A → List Rat) :
    (labels.flatMap parts).sum = (labels.map (fun a => (parts a).sum)).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

theorem rational_scatter_inner_sum (bound n i : Nat) (bounded : n ≤ bound)
    (first second : RationalSeries) :
    ((List.range (bound - i)).map
      (fun k => if n = i + (k + 1) then first i * second (k + 1) else 0)).sum =
        if i < n then first i * second (n - i) else 0 := by
  by_cases smaller : i < n
  · rw [ite_eq_left smaller]
    have index : n - i - 1 < bound - i := by omega
    have terms : ∀ k ∈ List.range (bound - i),
        (if n = i + (k + 1) then first i * second (k + 1) else 0) =
          (if n - i - 1 = k then first i * second (n - i) else 0) := by
      intro k _
      by_cases same : n = i + (k + 1)
      · have pos : n - i = k + 1 := by omega
        rw [ite_eq_left same, ite_eq_left (by omega), pos]
      · have different : n - i - 1 ≠ k := by omega
        simp only [same, different, ite_false]
    rw [List.map_congr_left terms]
    exact rational_range_single _ _ index _
  · rw [ite_eq_right smaller]
    have terms : ∀ k ∈ List.range (bound - i),
        (if n = i + (k + 1) then first i * second (k + 1) else 0) = (0 : Rat) := by
      intro k _
      rw [ite_eq_right (by omega)]
    exact (congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_rational _)

theorem rational_scatter_outer_sum (bound n : Nat) (bounded : n ≤ bound)
    (first second : RationalSeries) (zero : second 0 = 0) :
    ((List.range (bound + 1)).map
      (fun i => if i < n then first i * second (n - i) else 0)).sum =
        rationalSeriesProduct first second n := by
  induction bound generalizing n with
  | zero =>
    have same : n = 0 := by omega
    subst n
    simp only [rationalSeriesProduct, zero, Nat.zero_sub, Rat.mul_zero,
      Nat.not_lt_zero, ite_false, sum_map_zero_rational]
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
      by_cases proper : i < bound + 1
      · rw [ite_eq_left proper]
      · have endIndex : i = bound + 1 := by omega
        subst i
        simp only [Nat.lt_irrefl, ite_false, Nat.sub_self, zero, Rat.mul_zero]
    · rw [List.range_succ, List.map_append, List.sum_append]
      have last : ¬ bound + 1 < n := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, last,
        ite_false, Rat.add_zero]
      exact ih n (by omega)

theorem rational_polynomial_scatter_models (bound : Nat)
    (first second : RationalPolynomial) (left right : RationalSeries)
    (leftModel : RationalPolynomialModels bound first left)
    (rightModel : RationalPolynomialModels bound second right) (zero : right 0 = 0) :
    RationalPolynomialModels bound (rationalPolynomialScatter bound first second)
      (rationalSeriesProduct left right) := by
  rw [rational_polynomial_scatter_as_accumulate]
  constructor
  · rw [rational_polynomial_accumulate_length]
    exact (rational_polynomial_zero_models bound).1
  · intro n bounded
    rw [rational_polynomial_accumulate_read _ _ _ _ _
      (by rw [(rational_polynomial_zero_models bound).1]; omega),
      (rational_polynomial_zero_models bound).2 n bounded, Rat.zero_add]
    unfold rationalPolynomialScatterPairs
    rw [List.map_flatMap, rational_sum_flat_map]
    simp only [List.map_map, Function.comp_def]
    have rows : ∀ i ∈ List.range (bound + 1),
        ((List.range (bound - i)).map (fun k =>
          if n = i + (k + 1) then
            rationalPolynomialRead first i * rationalPolynomialRead second (k + 1) else 0)).sum =
          if i < n then left i * right (n - i) else 0 := by
      intro i member
      have iBound : i ≤ bound := by have := List.mem_range.mp member; omega
      have terms : ∀ k ∈ List.range (bound - i),
          (if n = i + (k + 1) then
            rationalPolynomialRead first i * rationalPolynomialRead second (k + 1) else 0) =
          (if n = i + (k + 1) then left i * right (k + 1) else 0) := by
        intro k member
        have kBound : k + 1 ≤ bound := by have := List.mem_range.mp member; omega
        rw [leftModel.2 i iBound, rightModel.2 (k + 1) kBound]
      rw [List.map_congr_left terms]
      exact rational_scatter_inner_sum bound n i bounded left right
    rw [List.map_congr_left rows]
    exact rational_scatter_outer_sum bound n bounded left right zero

end ReducibleFlow.Formal


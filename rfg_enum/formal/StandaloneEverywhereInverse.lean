module
public import StandaloneEverywhereExponential
public import OeisFlatReturnFiniteEvaluation

@[expose] public section

/-! Literal increasing-index `flat_return_closed.invser`: zero storage,
r[0]=1/a[0], guarded earlier reads, and r[n]=-s/a[0] overwrites. -/
namespace ReducibleFlow.Formal

theorem standalone_everywhere_overwrite_read (values : RationalPolynomial)
    (target n : Nat) (value : Rat) (bounded : n < values.length) :
    rationalPolynomialRead (values.set target value) n =
      if n = target then value else rationalPolynomialRead values n := by
  unfold rationalPolynomialRead
  rw [← List.getElem_eq_getD (h := by simpa using bounded), List.getElem_set]
  by_cases same : n = target
  · subst target
    simp only [ite_true]
  · simp only [same, Ne.symm same, ite_false]
    exact List.getElem_eq_getD 0

def standaloneEverywhereInverseSum (n : Nat) (content stored : RationalPolynomial) : Rat :=
  (List.range' 1 n).foldl (fun total k =>
    if rationalPolynomialRead content k = 0 then total else
      total + rationalPolynomialRead content k * rationalPolynomialRead stored (n - k)) 0

theorem standalone_everywhere_inverse_sum (n : Nat) (content stored : RationalPolynomial) :
    standaloneEverywhereInverseSum n content stored =
      ((List.range' 1 n).map (fun k =>
        rationalPolynomialRead content k * rationalPolynomialRead stored (n - k))).sum := by
  unfold standaloneEverywhereInverseSum
  have step : (fun total k =>
      if rationalPolynomialRead content k = 0 then total else
        total + rationalPolynomialRead content k * rationalPolynomialRead stored (n - k)) =
      (fun total k => total + rationalPolynomialRead content k * rationalPolynomialRead stored (n - k)) := by
    funext total k
    by_cases zero : rationalPolynomialRead content k = 0
    · simp only [zero, ite_true, Rat.zero_mul, Rat.add_zero]
    · rw [ite_eq_right zero]
  rw [step, List.sum_eq_foldl, List.foldl_map]

theorem standalone_everywhere_inverse_earlier (bound n k : Nat)
    (bounded : n ≤ bound) (member : k ∈ List.range' 1 n) :
    1 ≤ k ∧ k ≤ n ∧ n - k < n ∧ n - k ≤ bound := by
  obtain ⟨i, lower, equation⟩ := List.mem_range'.mp member
  simp only [Nat.one_mul] at equation
  omega

def standaloneEverywhereInverseStep (content stored : RationalPolynomial) (n : Nat) :
    RationalPolynomial :=
  stored.set n (-standaloneEverywhereInverseSum n content stored / rationalPolynomialRead content 0)

def standaloneEverywhereInverseCache (bound : Nat) (content : RationalPolynomial) :
    Nat → RationalPolynomial
  | 0 => (rationalPolynomialZero bound).set 0 (1 / rationalPolynomialRead content 0)
  | steps + 1 => standaloneEverywhereInverseStep content
      (standaloneEverywhereInverseCache bound content steps) (steps + 1)

theorem standalone_everywhere_inverse_cache_schedule (bound steps : Nat)
    (content : RationalPolynomial) :
    standaloneEverywhereInverseCache bound content steps =
      (List.range' 1 steps).foldl (standaloneEverywhereInverseStep content)
        ((rationalPolynomialZero bound).set 0 (1 / rationalPolynomialRead content 0)) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, standaloneEverywhereInverseCache, ih,
      Nat.add_comm 1]

theorem standalone_everywhere_inverse_cache_models (bound steps : Nat)
    (content : RationalPolynomial) (denominator : RationalSeries)
    (model : RationalPolynomialModels bound content denominator)
    (unit : denominator 0 = 1) (bounded : steps ≤ bound) :
    RationalPolynomialModels bound (standaloneEverywhereInverseCache bound content steps)
      (fun n => if n ≤ steps then rationalUnitQuotient denominator rationalSeriesOne n else 0) := by
  have constant : rationalPolynomialRead content 0 = 1 :=
    (model.2 0 (Nat.zero_le bound)).trans unit
  have inverseOne : (1 : Rat)⁻¹ = 1 := by decide +kernel
  induction steps with
  | zero =>
    constructor
    · simp only [standaloneEverywhereInverseCache, List.length_set,
        (rational_polynomial_zero_models bound).1]
    · intro n nBound
      rw [standaloneEverywhereInverseCache, standalone_everywhere_overwrite_read _ _ _ _
        (by rw [(rational_polynomial_zero_models bound).1]; omega), constant]
      by_cases same : n = 0
      · subst n
        simp only [ite_true, Nat.le_refl, rationalUnitQuotient, rationalSeriesOne]
        decide +kernel
      · simp only [same, ite_false, Nat.le_zero, (rational_polynomial_zero_models bound).2 n nBound]
  | succ steps ih =>
    have prior := ih (by omega)
    constructor
    · exact List.length_set.trans prior.1
    · intro n nBound
      change rationalPolynomialRead
        ((standaloneEverywhereInverseCache bound content steps).set (steps + 1)
          (-standaloneEverywhereInverseSum (steps + 1) content
            (standaloneEverywhereInverseCache bound content steps) / rationalPolynomialRead content 0)) n = _
      rw [standalone_everywhere_overwrite_read _ _ _ _ (by rw [prior.1]; omega)]
      by_cases same : n = steps + 1
      · subst n
        dsimp only
        rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _), constant, Rat.div_def, inverseOne, Rat.mul_one,
          standalone_everywhere_inverse_sum]
        have terms : ∀ k ∈ List.range' 1 (steps + 1),
            rationalPolynomialRead content k *
              rationalPolynomialRead (standaloneEverywhereInverseCache bound content steps) (steps + 1 - k) =
            denominator k * rationalUnitQuotient denominator rationalSeriesOne (steps + 1 - k) := by
          intro k member
          have earlier := standalone_everywhere_inverse_earlier bound (steps + 1) k bounded member
          rw [model.2 k (by omega), prior.2 (steps + 1 - k) earlier.2.2.2]
          dsimp only
          rw [ite_eq_left (by omega)]
        rw [List.map_congr_left terms, List.range'_eq_map_range]
        simp only [List.map_map, Function.comp_def, Nat.add_comm 1]
        rw [rational_range_fin_sum]
        simp only [Nat.add_sub_add_right]
        change -((List.finRange (steps + 1)).map (fun i => denominator (i.val + 1) *
          rationalUnitQuotient denominator rationalSeriesOne (steps - i.val))).sum =
          rationalUnitQuotient denominator rationalSeriesOne (steps + 1)
        rw [rationalUnitQuotient]
        simp only [rationalSeriesOne, Nat.succ_ne_zero, ite_false,
          Rat.sub_eq_add_neg, Rat.zero_add]
      · rw [ite_eq_right same, prior.2 n nBound]
        dsimp only
        have supported : n ≤ steps ↔ n ≤ steps + 1 := by omega
        simp only [supported]

def standaloneEverywhereInverse (bound : Nat) (content : RationalPolynomial) : RationalPolynomial :=
  standaloneEverywhereInverseCache bound content bound

theorem standalone_everywhere_inverse_models (bound : Nat)
    (content : RationalPolynomial) (denominator : RationalSeries)
    (model : RationalPolynomialModels bound content denominator) (unit : denominator 0 = 1) :
    RationalPolynomialModels bound (standaloneEverywhereInverse bound content)
      (rationalUnitQuotient denominator rationalSeriesOne) := by
  have result := standalone_everywhere_inverse_cache_models bound bound content denominator model unit (Nat.le_refl _)
  constructor
  · exact result.1
  · intro n bounded
    exact (result.2 n bounded).trans (ite_eq_left bounded)

end ReducibleFlow.Formal


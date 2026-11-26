module
public import RationalPowerComposition

@[expose] public section

/-! Stored rational coefficient vectors and the source's additive cell writes.
The fold reads its fixed operands and updates only its accumulator. -/
namespace ReducibleFlow.Formal

universe u

abbrev RationalPolynomial := List Rat

def rationalPolynomialRead (values : RationalPolynomial) (n : Nat) : Rat :=
  values.getD n 0

def rationalPolynomialOfSeries (bound : Nat) (series : RationalSeries) : RationalPolynomial :=
  List.ofFn (fun i : Fin (bound + 1) => series i.val)

def RationalPolynomialModels (bound : Nat) (values : RationalPolynomial)
    (series : RationalSeries) : Prop :=
  values.length = bound + 1 ∧ ∀ n, n ≤ bound → rationalPolynomialRead values n = series n

def rationalPolynomialZero (bound : Nat) : RationalPolynomial :=
  List.replicate (bound + 1) 0

def rationalPolynomialOne (bound : Nat) : RationalPolynomial :=
  1 :: List.replicate bound 0

theorem rational_polynomial_of_series_models (bound : Nat) (series : RationalSeries) :
    RationalPolynomialModels bound (rationalPolynomialOfSeries bound series) series := by
  constructor
  · simp [rationalPolynomialOfSeries]
  · intro n bounded
    unfold rationalPolynomialRead rationalPolynomialOfSeries
    rw [← List.getElem_eq_getD (h := by simp; omega)]
    simp only [List.getElem_ofFn]

theorem rational_polynomial_zero_models (bound : Nat) :
    RationalPolynomialModels bound (rationalPolynomialZero bound) (fun _ => 0) := by
  constructor
  · simp [rationalPolynomialZero]
  · intro n bounded
    unfold rationalPolynomialRead rationalPolynomialZero
    rw [← List.getElem_eq_getD (h := by simp; omega)]
    simp

theorem rational_polynomial_one_models (bound : Nat) :
    RationalPolynomialModels bound (rationalPolynomialOne bound) rationalSeriesOne := by
  constructor
  · simp [rationalPolynomialOne]
  · intro n bounded
    cases n with
    | zero => rfl
    | succ n =>
      change (List.replicate bound (0 : Rat)).getD n 0 = 0
      rw [← List.getElem_eq_getD (h := by simp; omega)]
      simp

def rationalPolynomialAddAt (values : RationalPolynomial) (target : Nat)
    (increment : Rat) : RationalPolynomial :=
  values.set target (rationalPolynomialRead values target + increment)

theorem rational_polynomial_add_length (values : RationalPolynomial) (target : Nat)
    (increment : Rat) :
    (rationalPolynomialAddAt values target increment).length = values.length := by
  exact List.length_set

theorem rational_polynomial_add_read (values : RationalPolynomial) (target n : Nat)
    (increment : Rat) (bounded : n < values.length) :
    rationalPolynomialRead (rationalPolynomialAddAt values target increment) n =
      rationalPolynomialRead values n + if n = target then increment else 0 := by
  unfold rationalPolynomialRead rationalPolynomialAddAt
  rw [← List.getElem_eq_getD (h := by simpa using bounded)]
  rw [List.getElem_set]
  by_cases same : n = target
  · subst target
    simp only [ite_true, rationalPolynomialRead]
  · simp only [Ne.symm same, same, ite_false, Rat.add_zero]
    exact List.getElem_eq_getD 0

theorem rational_polynomial_add_zero (values : RationalPolynomial) (target : Nat) :
    rationalPolynomialAddAt values target 0 = values := by
  apply List.ext_getElem
  · exact rational_polynomial_add_length _ _ _
  · intro n first second
    rw [List.getElem_eq_getD 0, List.getElem_eq_getD 0]
    change rationalPolynomialRead (rationalPolynomialAddAt values target 0) n =
      rationalPolynomialRead values n
    exact (rational_polynomial_add_read values target n 0 second).trans
      (by simp only [ite_self, Rat.add_zero])

def rationalPolynomialAccumulate {A : Type u} (labels : List A) (target : A → Nat)
    (increment : A → Rat) (values : RationalPolynomial) : RationalPolynomial :=
  labels.foldl (fun stored label => rationalPolynomialAddAt stored (target label) (increment label)) values

theorem rational_polynomial_accumulate_length {A : Type u} (labels : List A)
    (target : A → Nat) (increment : A → Rat) (values : RationalPolynomial) :
    (rationalPolynomialAccumulate labels target increment values).length = values.length := by
  induction labels generalizing values with
  | nil => rfl
  | cons label labels ih =>
    exact (ih (rationalPolynomialAddAt values (target label) (increment label))).trans
      (rational_polynomial_add_length _ _ _)

theorem rational_polynomial_accumulate_read {A : Type u} (labels : List A)
    (target : A → Nat) (increment : A → Rat) (values : RationalPolynomial)
    (n : Nat) (bounded : n < values.length) :
    rationalPolynomialRead (rationalPolynomialAccumulate labels target increment values) n =
      rationalPolynomialRead values n +
        (labels.map (fun label => if n = target label then increment label else 0)).sum := by
  induction labels generalizing values with
  | nil => simp [rationalPolynomialAccumulate, Rat.add_zero]
  | cons label labels ih =>
    change rationalPolynomialRead
      (rationalPolynomialAccumulate labels target increment
        (rationalPolynomialAddAt values (target label) (increment label))) n = _
    rw [ih _ (by simpa [rational_polynomial_add_length] using bounded),
      rational_polynomial_add_read _ _ _ _ bounded]
    simp only [List.map_cons, List.sum_cons, Rat.add_assoc]

theorem rational_range_single (bound n : Nat) (bounded : n < bound) (value : Rat) :
    ((List.range bound).map (fun k => if n = k then value else 0)).sum = value := by
  induction bound with
  | zero => omega
  | succ bound ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    by_cases same : n = bound
    · subst n
      have old : ((List.range bound).map (fun k => if bound = k then value else 0)).sum = 0 := by
        have terms : ∀ k ∈ List.range bound, (if bound = k then value else 0) = (0 : Rat) := by
          intro k member
          have small := List.mem_range.mp member
          rw [ite_eq_right (by omega)]
        exact (congrArg List.sum (List.map_congr_left terms)).trans (sum_map_zero_rational _)
      simp only [old, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ite_true, Rat.add_zero, Rat.zero_add]
    · rw [ih (by omega)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, same,
        ite_false, Rat.add_zero]

theorem rational_range_fin_sum (bound : Nat) (term : Nat → Rat) :
    ((List.range bound).map term).sum =
      ((List.finRange bound).map (fun i => term i.val)).sum := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
    rw [List.range_succ, List.finRange_succ_last]
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
      Fin.val_castSucc, Fin.val_last, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Rat.add_zero, ih]

end ReducibleFlow.Formal


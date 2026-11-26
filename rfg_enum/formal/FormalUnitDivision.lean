module
public import ReturnSeriesAlgebra
public import RationalFlatSeries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- Division by an EGF series whose constant coefficient is one. -/
def exponentialUnitQuotient (denominator numerator : IntegerSeries) : IntegerSeries
  | 0 => numerator 0
  | n + 1 => numerator (n + 1) - ((List.finRange (n + 1)).map (fun i =>
      (Binomial (n + 1) (i.val + 1) : Int) * denominator (i.val + 1) *
        exponentialUnitQuotient denominator numerator (n - i.val))).sum
termination_by n => n
decreasing_by omega

theorem exponential_unit_quotient_prefix (n : Nat)
    (firstDenominator secondDenominator firstNumerator secondNumerator : IntegerSeries)
    (sameDenominator : SeriesAgreeThrough n firstDenominator secondDenominator)
    (sameNumerator : SeriesAgreeThrough n firstNumerator secondNumerator) :
    exponentialUnitQuotient firstDenominator firstNumerator n =
      exponentialUnitQuotient secondDenominator secondNumerator n := by
  have through : ∀ m, SeriesAgreeThrough m firstDenominator secondDenominator →
      SeriesAgreeThrough m firstNumerator secondNumerator →
      exponentialUnitQuotient firstDenominator firstNumerator m =
        exponentialUnitQuotient secondDenominator secondNumerator m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro denominator numerator
      cases m with
      | zero => simpa only [exponentialUnitQuotient] using numerator 0 (Nat.le_refl _)
      | succ m =>
        rw [exponentialUnitQuotient, exponentialUnitQuotient, numerator (m + 1) (Nat.le_refl _)]
        apply congrArg (fun total : Int => secondNumerator (m + 1) - total)
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [denominator (i.val + 1) (by omega),
          ih (m - i.val) (by omega) (fun j bound => denominator j (by omega))
            (fun j bound => numerator j (by omega))]
  exact through n sameDenominator sameNumerator

theorem exponential_unit_product_next (denominator candidate : IntegerSeries)
    (unit : denominator 0 = 1) (n : Nat) :
    exponentialSeriesProduct denominator candidate (n + 1) = candidate (n + 1) +
      ((List.finRange (n + 1)).map (fun i =>
        (Binomial (n + 1) (i.val + 1) : Int) * denominator (i.val + 1) * candidate (n - i.val))).sum := by
  rw [exponential_product_as_prefix, int_prefix_sum_head]
  simp only [binomial_zero_column, Int.natCast_one, unit, Int.one_mul, Nat.sub_zero,
    Nat.add_sub_add_right]
  rfl

theorem exponential_unit_quotient_product (denominator numerator : IntegerSeries)
    (unit : denominator 0 = 1) :
    exponentialSeriesProduct denominator (exponentialUnitQuotient denominator numerator) = numerator := by
  funext n
  cases n with
  | zero => rw [exponential_product_zero, unit, Int.one_mul, exponentialUnitQuotient]
  | succ n =>
    rw [exponential_unit_product_next denominator _ unit n, exponentialUnitQuotient]
    omega

theorem exponential_unit_quotient_unique (denominator numerator candidate : IntegerSeries)
    (unit : denominator 0 = 1)
    (equation : exponentialSeriesProduct denominator candidate = numerator) :
    candidate = exponentialUnitQuotient denominator numerator := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have coefficient := congrArg (fun series : IntegerSeries => series n) equation
    cases n with
    | zero =>
      rw [exponential_product_zero, unit, Int.one_mul] at coefficient
      simpa only [exponentialUnitQuotient] using coefficient
    | succ n =>
      rw [exponential_unit_product_next denominator candidate unit n] at coefficient
      have tails := congrArg List.sum (List.map_congr_left
        (l := List.finRange (n + 1)) (fun i _ => congrArg
          (fun value => (Binomial (n + 1) (i.val + 1) : Int) * denominator (i.val + 1) * value)
          (ih (n - i.val) (by omega))))
      rw [tails] at coefficient
      rw [exponentialUnitQuotient]
      omega

/-- Literal Cauchy-series division by a denominator with constant one. -/
def rationalUnitQuotient (denominator numerator : RationalSeries) : RationalSeries
  | 0 => numerator 0
  | n + 1 => numerator (n + 1) - ((List.finRange (n + 1)).map (fun i =>
      denominator (i.val + 1) * rationalUnitQuotient denominator numerator (n - i.val))).sum
termination_by n => n
decreasing_by omega

theorem rational_unit_product_next (denominator candidate : RationalSeries)
    (unit : denominator 0 = 1) (n : Nat) :
    rationalSeriesProduct denominator candidate (n + 1) = candidate (n + 1) +
      ((List.finRange (n + 1)).map (fun i => denominator (i.val + 1) * candidate (n - i.val))).sum := by
  unfold rationalSeriesProduct
  rw [List.finRange_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map, Fin.val_zero, unit,
    Rat.one_mul, Nat.sub_zero, Function.comp_def, Fin.val_succ, Nat.add_sub_add_right]

theorem rational_unit_quotient_product (denominator numerator : RationalSeries)
    (unit : denominator 0 = 1) :
    rationalSeriesProduct denominator (rationalUnitQuotient denominator numerator) = numerator := by
  funext n
  cases n with
  | zero =>
    simp only [rationalSeriesProduct, List.finRange_succ, List.finRange_zero, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Fin.val_zero, unit, Nat.sub_zero,
      rationalUnitQuotient, Rat.one_mul, Rat.add_zero]
  | succ n =>
    rw [rational_unit_product_next denominator _ unit n, rationalUnitQuotient, Rat.sub_add_cancel]

theorem rational_unit_quotient_unique (denominator numerator candidate : RationalSeries)
    (unit : denominator 0 = 1)
    (equation : rationalSeriesProduct denominator candidate = numerator) :
    candidate = rationalUnitQuotient denominator numerator := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have coefficient := congrArg (fun series : RationalSeries => series n) equation
    have other := congrArg (fun series : RationalSeries => series n)
      (rational_unit_quotient_product denominator numerator unit)
    cases n with
    | zero =>
      simpa only [rationalSeriesProduct, List.finRange_succ, List.finRange_zero, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, Fin.val_zero, unit, Nat.sub_zero,
        Rat.one_mul, Rat.add_zero, rationalUnitQuotient] using coefficient
    | succ n =>
      rw [rational_unit_product_next denominator candidate unit n] at coefficient
      rw [rational_unit_product_next denominator _ unit n] at other
      have tails := congrArg List.sum (List.map_congr_left
        (l := List.finRange (n + 1)) (fun i _ => congrArg
          (fun value => denominator (i.val + 1) * value) (ih (n - i.val) (by omega))))
      rw [tails] at coefficient
      have equal := coefficient.trans other.symm
      rw [Rat.add_comm (candidate (n + 1)), Rat.add_comm (rationalUnitQuotient denominator numerator (n + 1))] at equal
      exact Rat.add_left_cancel _ equal

end ReducibleFlow.Formal


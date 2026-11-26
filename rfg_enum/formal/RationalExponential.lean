module
public import RationalSeriesNormalization

@[expose] public section

namespace ReducibleFlow.Formal

/-- For zero-constant content, the ordinary formal exponential,
specified by E(0)=1 and E'=C'E.
This coefficient recursion is over rational numbers, not integral EGFs. -/
def rationalSeriesExp (content : RationalSeries) : RationalSeries
  | 0 => 1
  | n + 1 => mkRat 1 (n + 1) * ((List.finRange (n + 1)).map (fun i =>
      (i.val + 1 : Nat) * content (i.val + 1) * rationalSeriesExp content (n - i.val))).sum
termination_by n => n
decreasing_by omega

theorem rational_exp_zero (content : RationalSeries) : rationalSeriesExp content 0 = 1 := by
  rw [rationalSeriesExp]

theorem rational_exp_recurrence (content : RationalSeries) (n : Nat) :
    rationalSeriesExp content (n + 1) = mkRat 1 (n + 1) *
      rationalSeriesProduct (rationalSeriesDerivative content) (rationalSeriesExp content) n := by
  rw [rationalSeriesExp]
  rfl

theorem rational_exp_differential (content : RationalSeries) :
    rationalSeriesDerivative (rationalSeriesExp content) =
      rationalSeriesProduct (rationalSeriesDerivative content) (rationalSeriesExp content) := by
  funext n
  change (n + 1 : Nat) * rationalSeriesExp content (n + 1) = _
  rw [rational_exp_recurrence, ← Rat.mul_assoc,
    Rat.mul_comm ((n + 1 : Nat) : Rat), rational_reciprocal_nat_cancel (n + 1) (by omega), Rat.one_mul]

def RationalSeriesAgreeThrough (n : Nat) (first second : RationalSeries) : Prop :=
  ∀ j, j ≤ n → first j = second j

theorem rational_product_prefix_congr (n : Nat) (first second third fourth : RationalSeries)
    (left : RationalSeriesAgreeThrough n first third) (right : RationalSeriesAgreeThrough n second fourth) :
    rationalSeriesProduct first second n = rationalSeriesProduct third fourth n := by
  unfold rationalSeriesProduct
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [left i.val (by omega), right (n - i.val) (by omega)]

theorem rational_exp_prefix (n : Nat) (first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    rationalSeriesExp first n = rationalSeriesExp second n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [rational_exp_zero, rational_exp_zero]
    | succ n =>
      rw [rationalSeriesExp, rationalSeriesExp]
      apply congrArg (fun value : Rat => mkRat 1 (n + 1) * value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [same (i.val + 1) (by omega), ih (n - i.val) (by omega)
        (fun j bound => same j (by omega))]

theorem rational_exp_unique (content candidate : RationalSeries) (zero : candidate 0 = 1)
    (differential : rationalSeriesDerivative candidate =
      rationalSeriesProduct (rationalSeriesDerivative content) candidate) :
    candidate = rationalSeriesExp content := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact zero.trans (rational_exp_zero content).symm
    | succ n =>
      have coefficient := congrArg (fun series : RationalSeries => series n) differential
      change (n + 1 : Nat) * candidate (n + 1) = _ at coefficient
      have isolated := congrArg (fun value : Rat => mkRat 1 (n + 1) * value) coefficient
      rw [← Rat.mul_assoc, rational_reciprocal_nat_cancel (n + 1) (by omega), Rat.one_mul] at isolated
      rw [isolated, rational_exp_recurrence]
      apply congrArg (fun value : Rat => mkRat 1 (n + 1) * value)
      exact rational_product_prefix_congr n _ _ _ _ (fun _ _ => rfl)
        (fun j bound => ih j (by omega))

/-- Normalized integer Bell exponentials are exactly ordinary rational
formal exponentials; the conversion is proved by the differential equation. -/
theorem normalized_series_exp (content : IntegerSeries) :
    normalizeExponentialSeries (exponentialSeriesExp content) =
      rationalSeriesExp (normalizeExponentialSeries content) := by
  apply rational_exp_unique
  · unfold normalizeExponentialSeries
    rw [exponential_series_exp_zero]
    change mkRat 1 1 = 1
    exact mk_rat_integer 1
  · have normalized := congrArg normalizeExponentialSeries (exponential_exp_derivative content)
    rw [normalized_series_derivative, normalized_series_product, normalized_series_derivative] at normalized
    exact normalized

end ReducibleFlow.Formal


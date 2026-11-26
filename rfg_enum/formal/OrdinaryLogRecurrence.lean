module
public import EulerOrdinaryExponentialSource

@[expose] public section

/-! Literal proper-range rational logarithm recurrence. All coefficients,
including the zero row, are retained; unit input gives its formal meaning. -/
namespace ReducibleFlow.Formal

def rationalSeriesLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n + 1 => content (n + 1) - mkRat 1 (n + 1) *
      ((List.finRange n).map (fun i =>
        (i.val + 1 : Nat) * rationalSeriesLog content (i.val + 1) * content (n - i.val))).sum
termination_by n => n
decreasing_by omega

theorem rational_log_zero (content : RationalSeries) : rationalSeriesLog content 0 = 0 := by rw [rationalSeriesLog]

theorem rational_log_prefix (n : Nat) (first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    rationalSeriesLog first n = rationalSeriesLog second n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [rational_log_zero, rational_log_zero]
    | succ n =>
      rw [rationalSeriesLog, rationalSeriesLog, same (n + 1) (Nat.le_refl _)]
      apply congrArg (fun value : Rat => second (n + 1) - mkRat 1 (n + 1) * value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (i.val + 1) (by omega) (fun j bound => same j (by omega)), same (n - i.val) (by omega)]

theorem rational_log_recurrence_unique (content candidate : RationalSeries)
    (zero : candidate 0 = 0)
    (recurrence : ∀ n, candidate (n + 1) = content (n + 1) - mkRat 1 (n + 1) *
      ((List.finRange n).map (fun i => (i.val + 1 : Nat) * candidate (i.val + 1) * content (n - i.val))).sum) :
    candidate = rationalSeriesLog content := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact zero.trans (rational_log_zero content).symm
    | succ n =>
      rw [recurrence, rationalSeriesLog]
      apply congrArg (fun value : Rat => content (n + 1) - mkRat 1 (n + 1) * value)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (i.val + 1) (by omega)]

theorem rational_sum_scale_left {A : Type} (labels : List A) (term : A → Rat) (factor : Rat) :
    (labels.map (fun a => factor * term a)).sum = factor * (labels.map term).sum := by
  induction labels with
  | nil => simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
  | cons a labels ih => simp only [List.map_cons, List.sum_cons, ih, Rat.mul_add]

theorem rational_proper_sum_reverse (n : Nat) (term : Nat → Rat) :
    ((List.finRange n).map (fun i => term (n - i.val))).sum =
      ((List.finRange n).map (fun i => term (i.val + 1))).sum := by
  calc
    _ = ((List.finRange n).reverse.map (fun i => term (i.val + 1))).sum := by
      rw [List.finRange_reverse, List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      apply congrArg term
      simp only [Fin.val_rev]
      omega
    _ = _ := by rw [List.map_reverse, List.sum_reverse]

end ReducibleFlow.Formal


module
public import StrongSetOrdinaryInverseModels
public import StandaloneEverywhereInverse

@[expose] public section

/-! Literal _ser_exp increasing n, range k=1..n, initial b[0]=1 and
stored zero default. Every valid nonempty input length/bound is covered. -/
namespace ReducibleFlow.Formal

def ordinaryExpSourceSum (content stored : RationalPolynomial) (n : Nat) : Rat :=
  ((List.range' 1 n).map (fun k : Nat => (k : Rat) * rationalPolynomialRead content k * rationalPolynomialRead stored (n - k))).sum

def ordinaryExpSourceStep (content stored : RationalPolynomial) (n : Nat) : RationalPolynomial :=
  stored.set n (ordinaryExpSourceSum content stored n / (n : Rat))

def ordinaryExpSourceCache (bound : Nat) (content : RationalPolynomial) : Nat → RationalPolynomial
  | 0 => (rationalPolynomialZero bound).set 0 1
  | steps + 1 => ordinaryExpSourceStep content (ordinaryExpSourceCache bound content steps) (steps + 1)

def ordinaryExpSource (content : RationalPolynomial) : RationalPolynomial :=
  ordinaryExpSourceCache (content.length - 1) content (content.length - 1)

theorem ordinary_exp_source_actual_schedule (bound steps : Nat) (content : RationalPolynomial) :
    ordinaryExpSourceCache bound content steps =
      (List.range' 1 steps).foldl (ordinaryExpSourceStep content) ((rationalPolynomialZero bound).set 0 1) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ordinaryExpSourceCache, ih, Nat.add_comm 1]

theorem ordinary_exp_source_sum_model (bound n : Nat) (content stored : RationalPolynomial)
    (series : RationalSeries) (contentModel : RationalPolynomialModels bound content series)
    (storedModel : RationalPolynomialModels bound stored (fun k => if k ≤ n then rationalSeriesExp series k else 0))
    (bounded : n + 1 ≤ bound) :
    ordinaryExpSourceSum content stored (n + 1) / (n + 1 : Nat) = rationalSeriesExp series (n + 1) := by
  unfold ordinaryExpSourceSum
  rw [List.range'_eq_map_range, List.map_map]
  simp only [Function.comp_def]
  have rows : ∀ k, k ∈ List.range (n + 1) →
      (1 + k : Nat) * rationalPolynomialRead content (1 + k) * rationalPolynomialRead stored (n + 1 - (1 + k)) =
        (k + 1 : Nat) * series (k + 1) * rationalSeriesExp series (n - k) := by
    intro k member
    have within := List.mem_range.mp member
    rw [contentModel.2 (1 + k) (by omega), storedModel.2 (n + 1 - (1 + k)) (by omega)]
    dsimp only
    rw [ite_eq_left (by omega)]
    rw [show n + 1 - (1 + k) = n - k from by omega, show 1 + k = k + 1 from by omega]
  have changed := congrArg List.sum (List.map_congr_left (fun k member => rows k member))
  rw [changed, rational_range_fin_sum, rationalSeriesExp]
  simp only [Rat.mkRat_eq_div, Rat.intCast_one, Rat.div_def, Rat.mul_one, Rat.mul_comm]

theorem ordinary_exp_source_cache_models (bound steps : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (contentModel : RationalPolynomialModels bound content series) (bounded : steps ≤ bound) :
    RationalPolynomialModels bound (ordinaryExpSourceCache bound content steps)
      (fun n => if n ≤ steps then rationalSeriesExp series n else 0) := by
  induction steps with
  | zero =>
    constructor
    · simp only [ordinaryExpSourceCache, List.length_set, (rational_polynomial_zero_models bound).1]
    · intro n within
      dsimp only
      rw [ordinaryExpSourceCache, standalone_everywhere_overwrite_read _ _ _ _
        (by rw [(rational_polynomial_zero_models bound).1]; omega)]
      by_cases empty : n = 0
      · subst n
        rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl 0), rational_exp_zero]
      · rw [ite_eq_right empty, (rational_polynomial_zero_models bound).2 n within, ite_eq_right (by omega)]
  | succ steps ih =>
    have previous := ih (by omega)
    constructor
    · rw [ordinaryExpSourceCache, ordinaryExpSourceStep, List.length_set]
      exact previous.1
    · intro n within
      dsimp only
      rw [ordinaryExpSourceCache, ordinaryExpSourceStep,
        standalone_everywhere_overwrite_read _ _ _ _ (by rw [previous.1]; omega)]
      by_cases new : n = steps + 1
      · subst n
        rw [ite_eq_left rfl, ordinary_exp_source_sum_model bound steps content _ series contentModel previous bounded, ite_eq_left (Nat.le_refl _)]
      · rw [ite_eq_right new, previous.2 n within]
        dsimp only
        by_cases earlier : n ≤ steps
        · rw [ite_eq_left earlier, ite_eq_left (by omega)]
        · rw [ite_eq_right earlier, ite_eq_right (by omega)]

theorem ordinary_exp_source_whole_models (bound : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (contentModel : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (ordinaryExpSource content) (rationalSeriesExp series) := by
  have length : content.length - 1 = bound := by have size := contentModel.1; omega
  unfold ordinaryExpSource
  rw [length]
  have cache := ordinary_exp_source_cache_models bound bound content series contentModel (Nat.le_refl _)
  exact ⟨cache.1, fun n within => (cache.2 n within).trans (ite_eq_left within)⟩

theorem ordinary_exp_source_whole_getter (bound n : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (contentModel : RationalPolynomialModels bound content series) (bounded : n ≤ bound) :
    (ordinaryExpSource content).getD n 0 = rationalSeriesExp series n :=
  (ordinary_exp_source_whole_models bound content series contentModel).2 n bounded

end ReducibleFlow.Formal


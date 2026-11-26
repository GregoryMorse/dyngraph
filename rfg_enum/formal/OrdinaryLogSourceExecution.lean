module
public import PrimitiveLogOrdinaryNormalization

@[expose] public section

/-! The written _ser_log zero-initialized increasing cache and exact whole
table/getters, including its literal empty-input return. -/
namespace ReducibleFlow.Formal

def ordinaryLogSourceSum (content stored : RationalPolynomial) (n : Nat) : Rat :=
  ((List.range' 1 (n - 1)).map (fun k : Nat =>
    (k : Rat) * rationalPolynomialRead stored k * rationalPolynomialRead content (n - k))).sum

def ordinaryLogSourceStep (content stored : RationalPolynomial) (n : Nat) : RationalPolynomial :=
  stored.set n (rationalPolynomialRead content n - ordinaryLogSourceSum content stored n / (n : Rat))

def ordinaryLogSourceCache (bound : Nat) (content : RationalPolynomial) : Nat → RationalPolynomial
  | 0 => rationalPolynomialZero bound
  | steps + 1 => ordinaryLogSourceStep content (ordinaryLogSourceCache bound content steps) (steps + 1)

def ordinaryLogSource (content : RationalPolynomial) : RationalPolynomial :=
  if content.length = 0 then []
  else ordinaryLogSourceCache (content.length - 1) content (content.length - 1)

theorem ordinary_log_source_empty_input : ordinaryLogSource [] = [] := rfl

theorem ordinary_log_source_actual_schedule (bound steps : Nat) (content : RationalPolynomial) :
    ordinaryLogSourceCache bound content steps =
      (List.range' 1 steps).foldl (ordinaryLogSourceStep content) (rationalPolynomialZero bound) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    rw [List.range'_1_concat, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ordinaryLogSourceCache, ih, Nat.add_comm 1]

theorem ordinary_log_source_step_model (bound n : Nat) (content stored : RationalPolynomial)
    (series : RationalSeries) (contentModel : RationalPolynomialModels bound content series)
    (storedModel : RationalPolynomialModels bound stored (fun k => if k ≤ n then rationalSeriesLog series k else 0))
    (bounded : n + 1 ≤ bound) :
    rationalPolynomialRead content (n + 1) - ordinaryLogSourceSum content stored (n + 1) / (n + 1 : Nat) =
      rationalSeriesLog series (n + 1) := by
  rw [contentModel.2 (n + 1) bounded]
  unfold ordinaryLogSourceSum
  rw [show n + 1 - 1 = n from by omega, List.range'_eq_map_range, List.map_map]
  simp only [Function.comp_def]
  have rows : ∀ k, k ∈ List.range n →
      (1 + k : Nat) * rationalPolynomialRead stored (1 + k) * rationalPolynomialRead content (n + 1 - (1 + k)) =
        (k + 1 : Nat) * rationalSeriesLog series (k + 1) * series (n - k) := by
    intro k member
    have within := List.mem_range.mp member
    rw [storedModel.2 (1 + k) (by omega), contentModel.2 (n + 1 - (1 + k)) (by omega)]
    dsimp only
    rw [ite_eq_left (by omega), show n + 1 - (1 + k) = n - k from by omega,
      show 1 + k = k + 1 from by omega]
  rw [congrArg List.sum (List.map_congr_left (fun k member => rows k member)), rational_range_fin_sum, rationalSeriesLog]
  simp only [Rat.mkRat_eq_div, Rat.intCast_one, Rat.div_def, Rat.mul_one, Rat.mul_comm]

theorem ordinary_log_source_cache_models (bound steps : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (contentModel : RationalPolynomialModels bound content series) (bounded : steps ≤ bound) :
    RationalPolynomialModels bound (ordinaryLogSourceCache bound content steps)
      (fun n => if n ≤ steps then rationalSeriesLog series n else 0) := by
  induction steps with
  | zero =>
    constructor
    · exact (rational_polynomial_zero_models bound).1
    · intro n within
      rw [ordinaryLogSourceCache, (rational_polynomial_zero_models bound).2 n within]
      dsimp only
      by_cases empty : n = 0
      · subst n
        rw [ite_eq_left (Nat.le_refl 0), rational_log_zero]
      · rw [ite_eq_right (by omega)]
  | succ steps ih =>
    have previous := ih (by omega)
    constructor
    · rw [ordinaryLogSourceCache, ordinaryLogSourceStep, List.length_set]
      exact previous.1
    · intro n within
      dsimp only
      rw [ordinaryLogSourceCache, ordinaryLogSourceStep,
        standalone_everywhere_overwrite_read _ _ _ _ (by rw [previous.1]; omega)]
      by_cases new : n = steps + 1
      · subst n
        rw [ite_eq_left rfl, ordinary_log_source_step_model bound steps content _ series contentModel previous bounded,
          ite_eq_left (Nat.le_refl _)]
      · rw [ite_eq_right new, previous.2 n within]
        dsimp only
        by_cases earlier : n ≤ steps
        · rw [ite_eq_left earlier, ite_eq_left (by omega)]
        · rw [ite_eq_right earlier, ite_eq_right (by omega)]

theorem ordinary_log_source_whole_models (bound : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (contentModel : RationalPolynomialModels bound content series) :
    RationalPolynomialModels bound (ordinaryLogSource content) (rationalSeriesLog series) := by
  have length : content.length - 1 = bound := by have size := contentModel.1; omega
  unfold ordinaryLogSource
  rw [ite_eq_right (by rw [contentModel.1]; omega), length]
  have cache := ordinary_log_source_cache_models bound bound content series contentModel (Nat.le_refl _)
  exact ⟨cache.1, fun n within => (cache.2 n within).trans (ite_eq_left within)⟩

theorem ordinary_log_source_whole_getter (bound n : Nat) (content : RationalPolynomial) (series : RationalSeries)
    (contentModel : RationalPolynomialModels bound content series) (bounded : n ≤ bound) :
    (ordinaryLogSource content).getD n 0 = rationalSeriesLog series n :=
  (ordinary_log_source_whole_models bound content series contentModel).2 n bounded

end ReducibleFlow.Formal


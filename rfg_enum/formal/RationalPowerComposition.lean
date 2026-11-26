module
public import ExponentialMonomialPowers
public import RationalExponential

@[expose] public section

/-! Literal ordinary Cauchy powers and finite formal substitution. For
zero-constant content, the full coefficient agrees with Bell composition
after the exact factorial normalization. -/
namespace ReducibleFlow.Formal

universe u

theorem sum_map_zero_rational {A : Type u} (labels : List A) :
    (labels.map (fun _ => (0 : Rat))).sum = 0 := by
  induction labels with
  | nil => rfl
  | cons a labels ih => simp only [List.map_cons, List.sum_cons, ih, Rat.zero_add]

def rationalSeriesPower (content : RationalSeries) : Nat → RationalSeries
  | 0 => rationalSeriesOne
  | k + 1 => rationalSeriesProduct (rationalSeriesPower content k) content

theorem rational_power_prefix (n k : Nat) (first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    rationalSeriesPower first k n = rationalSeriesPower second k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [rationalSeriesPower, rationalSeriesPower]
    exact rational_product_prefix_congr n _ _ _ _
      (fun j bound => ih j (fun i smaller => same i (by omega))) same

theorem rational_power_above_size (content : RationalSeries) (zero : content 0 = 0)
    (n k : Nat) (above : n < k) : rationalSeriesPower content k n = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [rationalSeriesPower]
    unfold rationalSeriesProduct
    have terms : ∀ i : Fin (n + 1),
        rationalSeriesPower content k i.val * content (n - i.val) = 0 := by
      intro i
      by_cases same : n - i.val = 0
      · rw [same, zero, Rat.mul_zero]
      · rw [ih i.val (by omega), Rat.zero_mul]
    exact (congrArg List.sum (List.map_congr_left (fun i _ => terms i))).trans
      (sum_map_zero_rational _)

theorem normalized_series_power (content : IntegerSeries) (k : Nat) :
    normalizeExponentialSeries (exponentialSeriesPower content k) =
      rationalSeriesPower (normalizeExponentialSeries content) k := by
  induction k with
  | zero => exact normalized_series_one
  | succ k ih =>
    rw [exponentialSeriesPower, rationalSeriesPower, normalized_series_product, ih]

def rationalSeriesCompose (outer inner : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n + 1)).map (fun b => outer b.val * rationalSeriesPower inner b.val n)).sum

theorem rational_compose_prefix (n : Nat) (outer first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    rationalSeriesCompose outer first n = rationalSeriesCompose outer second n := by
  unfold rationalSeriesCompose
  apply congrArg List.sum
  exact List.map_congr_left (fun b _ => congrArg (fun value => outer b.val * value)
    (rational_power_prefix n b.val first second same))

theorem rational_factorial_composition_product (factor den : Nat) (nonzero : factor ≠ 0)
    (outer column : Int) :
    mkRat outer factor * mkRat ((factor : Int) * column) den = mkRat (column * outer) den := by
  rw [Rat.mkRat_mul_mkRat]
  have numerator : outer * ((factor : Int) * column) = (factor : Int) * (column * outer) := by
    simp only [Int.mul_assoc, Int.mul_comm]
  rw [numerator, Rat.mkRat_mul_left nonzero]

theorem normalized_series_composition (outer inner : IntegerSeries) (zero : inner 0 = 0) :
    normalizeExponentialSeries (exponentialSeriesCompose outer inner) =
      rationalSeriesCompose (normalizeExponentialSeries outer) (normalizeExponentialSeries inner) := by
  funext n
  change mkRat (((List.finRange (n + 1)).map (fun b => integerBellTable inner n b.val * outer b.val)).sum)
      (Factorial n) = _
  rw [sum_mk_rat_common_den _ _ _ (factorial_nonzero n)]
  unfold rationalSeriesCompose
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  rw [← normalized_series_power inner b.val]
  change mkRat (integerBellTable inner n b.val * outer b.val) (Factorial n) =
    mkRat (outer b.val) (Factorial b.val) *
      mkRat (exponentialSeriesPower inner b.val n) (Factorial n)
  rw [exponential_power_bell_column inner zero]
  exact (rational_factorial_composition_product (Factorial b.val) (Factorial n)
    (factorial_nonzero b.val) (outer b.val) (integerBellTable inner n b.val)).symm

end ReducibleFlow.Formal


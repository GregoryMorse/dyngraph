module
public import RationalMobiusEulerInversion

@[expose] public section

/-! The exponential of the negative of actual integer content is its
full series inverse; the ordinary normalization is exact. -/
namespace ReducibleFlow.Formal

theorem exponential_negative_content_whole_inverse (content : IntegerSeries) :
    exponentialSeriesProduct (exponentialSeriesExp content) (exponentialSeriesExp (fun n => -content n)) = exponentialSeriesOne := by
  have differential := exponential_product_derivative (exponentialSeriesExp content) (exponentialSeriesExp (fun n => -content n))
  rw [exponential_exp_derivative, exponential_exp_derivative] at differential
  change seriesDerivative (exponentialSeriesProduct (exponentialSeriesExp content) (exponentialSeriesExp (fun n => -content n))) =
    fun n => exponentialSeriesProduct (exponentialSeriesProduct (seriesDerivative content) (exponentialSeriesExp content))
      (exponentialSeriesExp (fun n => -content n)) n +
      exponentialSeriesProduct (exponentialSeriesExp content)
        (exponentialSeriesProduct (fun n => -seriesDerivative content n) (exponentialSeriesExp (fun n => -content n))) n at differential
  have negative : (fun n => -seriesDerivative content n) = fun n => (-1 : Int) * seriesDerivative content n := by
    funext n
    rw [Int.neg_one_mul]
  rw [negative, exponential_product_scale_left, exponential_product_scale_right,
    exponential_product_associative, ← exponential_product_associative (exponentialSeriesExp content)
      (seriesDerivative content) (exponentialSeriesExp (fun n => -content n)),
    exponential_product_commutative (exponentialSeriesExp content) (seriesDerivative content)] at differential
  simp only [exponential_product_associative, Int.neg_one_mul] at differential
  funext n
  cases n with
  | zero => rw [exponential_product_zero, exponential_series_exp_zero, exponential_series_exp_zero]; rfl
  | succ n =>
    have coefficient := congrFun differential n
    change exponentialSeriesProduct (exponentialSeriesExp content) (exponentialSeriesExp (fun n => -content n)) (n + 1) = _ at coefficient
    change _ = 0
    omega

theorem normalized_exponential_negative_whole_inverse (content : IntegerSeries) :
    rationalSeriesProduct (rationalSeriesExp (normalizeExponentialSeries content))
      (rationalSeriesExp (fun n => -normalizeExponentialSeries content n)) = rationalSeriesOne := by
  have normalized := congrArg normalizeExponentialSeries (exponential_negative_content_whole_inverse content)
  rw [normalized_series_product, normalized_series_exp, normalized_series_exp,
    normalized_series_neg, normalized_series_one] at normalized
  exact normalized

end ReducibleFlow.Formal


module
public import ReturnSeriesPrefix

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace ReducibleFlow.Formal


def rationalReturnDenominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n -
    2 * rationalSeriesProduct tau (rationalSeriesExp tau) n

def rationalReturnNumerator (tau : RationalSeries) : RationalSeries :=
  rationalSeriesProduct (rationalSeriesProduct tau (rationalSeriesExp tau))
    (fun n => 2 * rationalSeriesExp tau n - rationalSeriesOne n)

theorem normalized_return_denominator (tau : IntegerSeries) :
    normalizeExponentialSeries (returnSeriesDenominator tau) =
      rationalReturnDenominator (normalizeExponentialSeries tau) := by
  unfold returnSeriesDenominator returnSeriesA rationalReturnDenominator
  rw [normalized_series_subtract, normalized_series_subtract, normalized_series_scale,
    normalized_series_scale, normalized_series_product, normalized_series_exp, normalized_series_one]
  rfl

theorem normalized_return_numerator (tau : IntegerSeries) :
    normalizeExponentialSeries (returnSeriesNumerator tau) =
      rationalReturnNumerator (normalizeExponentialSeries tau) := by
  unfold returnSeriesNumerator returnSeriesA rationalReturnNumerator
  rw [normalized_series_product, normalized_series_product, normalized_series_exp,
    normalized_series_subtract, normalized_series_scale, normalized_series_exp, normalized_series_one]
  rfl

noncomputable def actualRationalMarkedFlat : RationalSeries := normalizeExponentialSeries actualMarkedFlatSeries
noncomputable def actualRationalReturnLeaf : RationalSeries := normalizeExponentialSeries actualReturnLeafSeries

theorem actual_rational_return_denominator_unit : rationalReturnDenominator actualRationalFlatTau 0 = 1 := by
  have unit := return_denominator_unit actualFlatTau actual_flat_tau_zero
  have normalized := congrArg (fun value : Int => mkRat value 1) unit
  change normalizeExponentialSeries (returnSeriesDenominator actualFlatTau) 0 = 1 at normalized
  rw [normalized_return_denominator] at normalized
  exact normalized

theorem actual_rational_marked_denominator_identity :
    rationalSeriesProduct (rationalReturnDenominator actualRationalFlatTau) actualRationalMarkedFlat =
      rationalReturnNumerator actualRationalFlatTau := by
  have normalized := congrArg normalizeExponentialSeries actual_marked_flat_denominator_identity
  rw [normalized_series_product, normalized_return_denominator, normalized_return_numerator] at normalized
  exact normalized

/-- Literal ordinary rational formal-series closed form
P = tau exp(tau) (2 exp(tau)-1) / (2 exp(tau)-1-2 tau exp(tau)).
The denominator has constant one, so the coefficient quotient exists
and is unique over all rational sequences, not only integer EGFs. -/
theorem actual_rational_marked_closed_form :
    actualRationalMarkedFlat = rationalUnitQuotient
      (rationalReturnDenominator actualRationalFlatTau) (rationalReturnNumerator actualRationalFlatTau) :=
  rational_unit_quotient_unique _ _ _ actual_rational_return_denominator_unit
    actual_rational_marked_denominator_identity

theorem actual_rational_return_closed_form :
    actualRationalReturnLeaf = fun n => rationalSeriesExp actualRationalFlatTau n +
      rationalUnitQuotient (rationalReturnDenominator actualRationalFlatTau)
        (rationalReturnNumerator actualRationalFlatTau) n := by
  have normalized := congrArg normalizeExponentialSeries actual_return_leaf_series_split
  rw [normalized_series_add] at normalized
  change actualRationalReturnLeaf = fun n => actualRationalFlatCounts n + actualRationalMarkedFlat n at normalized
  rw [actual_rational_flat_system.2.1, actual_rational_marked_closed_form] at normalized
  exact normalized

theorem actual_rational_return_coefficient (n : Nat) :
    actualRationalReturnLeaf n = mkRat (ReturnLeafNumber n : Int) (Factorial n) := rfl

end ReducibleFlow.Formal


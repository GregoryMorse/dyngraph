module
public import FormalUnitDivision
public import FlatCoefficientCertificates

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace ReducibleFlow.Formal

def returnCoefficientCount (n : Nat) : Int := flatSeriesCount n +
  exponentialUnitQuotient (returnSeriesDenominator flatSeriesTau) (returnSeriesNumerator flatSeriesTau) n


theorem return_series_denominator_causal : SeriesCausal returnSeriesDenominator := by
  have a : SeriesCausal returnSeriesA :=
    subtract_series_operator_causal _ _
      (scale_series_operator_causal 2 exponentialSeriesExp exponential_series_exp_causal)
      (constant_series_operator_causal exponentialSeriesOne)
  have product : SeriesCausal (fun tau => exponentialSeriesProduct tau (exponentialSeriesExp tau)) :=
    product_series_operator_causal _ _ identity_series_operator_causal exponential_series_exp_causal
  exact subtract_series_operator_causal _ _ a (scale_series_operator_causal 2 _ product)

theorem return_series_numerator_causal : SeriesCausal returnSeriesNumerator := by
  have a : SeriesCausal returnSeriesA :=
    subtract_series_operator_causal _ _
      (scale_series_operator_causal 2 exponentialSeriesExp exponential_series_exp_causal)
      (constant_series_operator_causal exponentialSeriesOne)
  have product : SeriesCausal (fun tau => exponentialSeriesProduct tau (exponentialSeriesExp tau)) :=
    product_series_operator_causal _ _ identity_series_operator_causal exponential_series_exp_causal
  exact product_series_operator_causal _ _ product a

theorem return_coefficient_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    returnCoefficientCount n = exponentialSeriesExp flatTauPrefixCertificate n +
      exponentialUnitQuotient (returnSeriesDenominator flatTauPrefixCertificate)
        (returnSeriesNumerator flatTauPrefixCertificate) n := by
  have agreement : SeriesAgreeThrough n flatSeriesTau flatTauPrefixCertificate :=
    fun j smaller => flat_tau_prefix_certificate j (Nat.le_trans smaller bound)
  have denominator : SeriesAgreeThrough n (returnSeriesDenominator flatSeriesTau)
      (returnSeriesDenominator flatTauPrefixCertificate) :=
    fun j smaller => return_series_denominator_causal j _ _
      (fun k lower => agreement k (Nat.le_trans lower smaller))
  have numerator : SeriesAgreeThrough n (returnSeriesNumerator flatSeriesTau)
      (returnSeriesNumerator flatTauPrefixCertificate) :=
    fun j smaller => return_series_numerator_causal j _ _
      (fun k lower => agreement k (Nat.le_trans lower smaller))
  change exponentialSeriesExp flatSeriesTau n + _ = _
  rw [exponential_series_exp_causal n _ _ agreement,
    exponential_unit_quotient_prefix n _ _ _ _ denominator numerator]

def tauExpProductPrefixCertificate : IntegerSeries
  | 0 => 0
  | 1 => 1
  | 2 => 8
  | 3 => 117
  | 4 => 2552
  | 5 => 74585
  | 6 => 2741700
  | _ => 0

theorem tau_exp_product_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    exponentialSeriesProduct flatTauPrefixCertificate
      (exponentialSeriesExp flatTauPrefixCertificate) n = tauExpProductPrefixCertificate n := by
  rw [exponential_product_prefix_congr n _ _ flatTauPrefixCertificate flatExpPrefixCertificate
    (fun _ _ => rfl) (fun j smaller => flat_exp_prefix_certificate j (Nat.le_trans smaller bound))]
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases alternatives with equal | equal | equal | equal | equal | equal | equal
  all_goals
    subst n
    decide +kernel

def returnDenominatorPrefixCertificate : IntegerSeries
  | 0 => 1
  | 1 => 0
  | 2 => -2
  | 3 => -40
  | 4 => -990
  | 5 => -31008
  | 6 => -1191010
  | _ => 0

def returnNumeratorPrefixCertificate : IntegerSeries
  | 0 => 0
  | 1 => 1
  | 2 => 12
  | 3 => 207
  | 4 => 4936
  | 5 => 152575
  | 6 => 5829252
  | _ => 0

theorem return_denominator_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    returnSeriesDenominator flatTauPrefixCertificate n = returnDenominatorPrefixCertificate n := by
  unfold returnSeriesDenominator returnSeriesA
  rw [flat_exp_prefix_certificate n bound, tau_exp_product_prefix_certificate n bound]
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases alternatives with equal | equal | equal | equal | equal | equal | equal
  all_goals
    subst n
    decide +kernel

theorem return_numerator_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    returnSeriesNumerator flatTauPrefixCertificate n = returnNumeratorPrefixCertificate n := by
  unfold returnSeriesNumerator returnSeriesA
  rw [exponential_product_prefix_congr n _ _ tauExpProductPrefixCertificate
    (fun j => 2 * flatExpPrefixCertificate j - exponentialSeriesOne j)
    (fun j smaller => tau_exp_product_prefix_certificate j (Nat.le_trans smaller bound))
    (fun j smaller => by
      dsimp only
      rw [flat_exp_prefix_certificate j (Nat.le_trans smaller bound)])]
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases alternatives with equal | equal | equal | equal | equal | equal | equal
  all_goals
    subst n
    decide +kernel

end ReducibleFlow.Formal


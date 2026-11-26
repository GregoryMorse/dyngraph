module
public import ExponentialSeriesCoefficients
public import ExponentialProductAlgebra

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace ReducibleFlow.Formal

/-- A bounded arithmetic certificate, proved below from the defining
recurrence. It does not replace the all-orders series evaluator. -/
def flatTauPrefixCertificate : IntegerSeries
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 78
  | 4 => 1600
  | 5 => 45020
  | 6 => 1612644
  | _ => 0

def flatExpPrefixCertificate : IntegerSeries
  | 0 => 1
  | 1 => 1
  | 2 => 7
  | 3 => 97
  | 4 => 2057
  | 5 => 59081
  | 6 => 2146195
  | _ => 0

set_option maxHeartbeats 1600000 in
theorem flat_exp_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    exponentialSeriesExp flatTauPrefixCertificate n = flatExpPrefixCertificate n := by
  have alternatives : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases alternatives with equal | equal | equal | equal | equal | equal | equal
  all_goals
    subst n
    decide +kernel

set_option maxHeartbeats 1600000 in
theorem flat_tau_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    flatSeriesTau n = flatTauPrefixCertificate n := by
  have through : ∀ m, m ≤ 6 → flatSeriesTau m = flatTauPrefixCertificate m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro bounded
      cases m with
      | zero => exact flat_series_tau_zero
      | succ m =>
        have agreement : SeriesAgreeThrough m flatSeriesTau flatTauPrefixCertificate :=
          fun j smaller => ih j (by omega) (by omega)
        have equation := flat_series_tau_equation m
        rw [flat_series_right_causal m flatSeriesTau flatTauPrefixCertificate agreement] at equation
        have control : (m + 1 : Nat) * flatSeriesRight flatTauPrefixCertificate m =
            flatTauPrefixCertificate (m + 1) := by
          have finiteRight := exponential_product_prefix_congr m
            (fun j => 2 * exponentialSeriesExp flatTauPrefixCertificate j - exponentialSeriesOne j)
            (fun j => 2 * exponentialSeriesExp flatTauPrefixCertificate j - exponentialSeriesOne j - flatTauPrefixCertificate j)
            (fun j => 2 * flatExpPrefixCertificate j - exponentialSeriesOne j)
            (fun j => 2 * flatExpPrefixCertificate j - exponentialSeriesOne j - flatTauPrefixCertificate j)
            (fun j smaller => by
              dsimp only
              rw [flat_exp_prefix_certificate j (by omega)])
            (fun j smaller => by
              dsimp only
              rw [flat_exp_prefix_certificate j (by omega)])
          change flatSeriesRight flatTauPrefixCertificate m = _ at finiteRight
          rw [finiteRight]
          have alternatives : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
          rcases alternatives with equal | equal | equal | equal | equal | equal
          all_goals
            subst m
            decide +kernel
        exact equation.trans control
  exact through n bound

end ReducibleFlow.Formal


module
public import CausalSeries
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace ReducibleFlow.Formal

/-- Bell coefficients for the exponential of an integer-valued EGF
with zero constant term. Inputs and outputs are factorial-scaled coefficients. -/
def integerBellTable (content : IntegerSeries) : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => ((List.finRange (n + 1)).map (fun i =>
      (Binomial n i.val : Int) * content (i.val + 1) * integerBellTable content (n - i.val) k)).sum
termination_by n _ => n
decreasing_by omega

theorem integer_bell_table_prefix (n k : Nat) (first second : IntegerSeries)
    (same : SeriesAgreeThrough n first second) : integerBellTable first n k = integerBellTable second n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero => cases k <;> rw [integerBellTable, integerBellTable]
    | succ n =>
      cases k with
      | zero => rw [integerBellTable, integerBellTable]
      | succ k =>
        rw [integerBellTable, integerBellTable]
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [same (i.val + 1) (by omega)]
        rw [ih (n - i.val) (by omega) k (fun j bound => same j (by omega))]

def exponentialSeriesExp (series : IntegerSeries) : IntegerSeries :=
  fun n => ((List.finRange (n + 1)).map (fun k => integerBellTable series n k.val)).sum

theorem exponential_series_exp_causal : SeriesCausal exponentialSeriesExp := by
  intro n first second same
  unfold exponentialSeriesExp
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  exact integer_bell_table_prefix n k.val first second same

theorem exponential_series_exp_zero (series : IntegerSeries) : exponentialSeriesExp series 0 = 1 := by
  cbv

def exponentialSeriesOne : IntegerSeries := fun n => if n = 0 then 1 else 0

def flatSeriesRight : IntegerSeries → IntegerSeries := fun series =>
  exponentialSeriesProduct
    (fun n => 2 * exponentialSeriesExp series n - exponentialSeriesOne n)
    (fun n => 2 * exponentialSeriesExp series n - exponentialSeriesOne n - series n)

theorem flat_series_right_causal : SeriesCausal flatSeriesRight := by
  have twice := scale_series_operator_causal 2 exponentialSeriesExp exponential_series_exp_causal
  have first := subtract_series_operator_causal _ _ twice (constant_series_operator_causal exponentialSeriesOne)
  exact product_series_operator_causal _ _ first
    (subtract_series_operator_causal _ _ first identity_series_operator_causal)

def flatSeriesTau : IntegerSeries := solveShiftedSeries flatSeriesRight (fun n => (n : Int))
def flatSeriesCount : IntegerSeries := exponentialSeriesExp flatSeriesTau

theorem flat_series_tau_zero : flatSeriesTau 0 = 0 := shifted_series_zero _ _

/-- Coefficient form of tau = x (2 exp(tau)-1)(2 exp(tau)-1-tau).
The factor n+1 is multiplication by x in factorial-scaled EGF coordinates. -/
theorem flat_series_tau_equation (n : Nat) :
    flatSeriesTau (n + 1) = (n + 1 : Nat) * flatSeriesRight flatSeriesTau n :=
  shifted_series_equation _ _ flat_series_right_causal n

theorem flat_series_tau_unique (series : IntegerSeries) (zero : series 0 = 0)
    (equation : ∀ n, series (n + 1) = (n + 1 : Nat) * flatSeriesRight series n) : series = flatSeriesTau :=
  shifted_series_unique _ _ flat_series_right_causal series zero equation

theorem flat_series_count_zero : flatSeriesCount 0 = 1 := exponential_series_exp_zero _

def FlatCoefficientSystem (tau counts : IntegerSeries) : Prop :=
  tau 0 = 0 ∧ counts = exponentialSeriesExp tau ∧
    ∀ n, tau (n + 1) = (n + 1 : Nat) * flatSeriesRight tau n

theorem flat_coefficient_system_solution : FlatCoefficientSystem flatSeriesTau flatSeriesCount :=
  ⟨flat_series_tau_zero, rfl, flat_series_tau_equation⟩

theorem flat_coefficient_system_unique (tau counts : IntegerSeries)
    (system : FlatCoefficientSystem tau counts) : tau = flatSeriesTau ∧ counts = flatSeriesCount := by
  have tauEqual := flat_series_tau_unique tau system.1 system.2.2
  exact ⟨tauEqual, system.2.1.trans (congrArg exponentialSeriesExp tauEqual)⟩

end ReducibleFlow.Formal


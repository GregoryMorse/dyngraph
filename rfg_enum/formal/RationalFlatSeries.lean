module
public import RationalExponential
public import ActualFlatSeries

@[expose] public section

namespace ReducibleFlow.Formal

def rationalFlatRight (series : RationalSeries) : RationalSeries :=
  rationalSeriesProduct
    (fun n => 2 * rationalSeriesExp series n - rationalSeriesOne n)
    (fun n => 2 * rationalSeriesExp series n - rationalSeriesOne n - series n)

def RationalFlatSystem (tau counts : RationalSeries) : Prop :=
  tau 0 = 0 ∧ counts = rationalSeriesExp tau ∧ tau = rationalSeriesShift (rationalFlatRight tau)

theorem normalized_flat_right (series : IntegerSeries) :
    normalizeExponentialSeries (flatSeriesRight series) =
      rationalFlatRight (normalizeExponentialSeries series) := by
  unfold flatSeriesRight rationalFlatRight
  rw [normalized_series_product, normalized_series_subtract,
    normalized_series_subtract, normalized_series_subtract, normalized_series_scale,
    normalized_series_exp, normalized_series_one]
  rfl

theorem rational_flat_right_prefix (n : Nat) (first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    rationalFlatRight first n = rationalFlatRight second n := by
  unfold rationalFlatRight
  apply rational_product_prefix_congr
  · intro m bound
    dsimp only
    rw [rational_exp_prefix m first second (fun j lower => same j (by omega))]
  · intro m bound
    dsimp only
    rw [rational_exp_prefix m first second (fun j lower => same j (by omega)), same m bound]

theorem rational_flat_system_unique (firstTau firstCounts secondTau secondCounts : RationalSeries)
    (first : RationalFlatSystem firstTau firstCounts) (second : RationalFlatSystem secondTau secondCounts) :
    firstTau = secondTau ∧ firstCounts = secondCounts := by
  have taus : firstTau = secondTau := by
    funext n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero => exact first.1.trans second.1.symm
      | succ n =>
        have firstEquation := congrArg (fun series : RationalSeries => series (n + 1)) first.2.2
        have secondEquation := congrArg (fun series : RationalSeries => series (n + 1)) second.2.2
        change firstTau (n + 1) = rationalFlatRight firstTau n at firstEquation
        change secondTau (n + 1) = rationalFlatRight secondTau n at secondEquation
        rw [firstEquation, secondEquation]
        exact rational_flat_right_prefix n firstTau secondTau (fun j bound => ih j (by omega))
  exact ⟨taus, first.2.1.trans ((congrArg rationalSeriesExp taus).trans second.2.1.symm)⟩

noncomputable def actualRationalFlatTau : RationalSeries := normalizeExponentialSeries actualFlatTau
noncomputable def actualRationalFlatCounts : RationalSeries := normalizeExponentialSeries flatGraphSeries

theorem actual_rational_flat_coefficient (n : Nat) :
    actualRationalFlatCounts n = mkRat (FlatNumber n : Int) (Factorial n) := rfl

/-- The manuscript's fixed point in literal rational formal-series
coordinates: F=exp(tau), tau=x(2exp(tau)-1)(2exp(tau)-1-tau). -/
theorem actual_rational_flat_system : RationalFlatSystem actualRationalFlatTau actualRationalFlatCounts := by
  refine ⟨?_, ?_, ?_⟩
  · change mkRat (actualFlatTau 0) (Factorial 0) = 0
    rw [actual_flat_tau_zero, Rat.zero_mkRat]
  · have normalized := congrArg normalizeExponentialSeries actual_flat_series_exponential
    rw [normalized_series_exp] at normalized
    exact normalized
  · have normalized := congrArg normalizeExponentialSeries actual_flat_tau_shift_identity
    rw [normalized_series_shift, normalized_flat_right] at normalized
    exact normalized

theorem actual_rational_flat_unique (tau counts : RationalSeries) (system : RationalFlatSystem tau counts) :
    tau = actualRationalFlatTau ∧ counts = actualRationalFlatCounts :=
  rational_flat_system_unique _ _ _ _ system actual_rational_flat_system

end ReducibleFlow.Formal


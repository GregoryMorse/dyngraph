module
public import FocusTreeEquation
public import ExponentialSubstitutionIdentities
public import FlatSeriesControls

@[expose] public section

namespace ReducibleFlow.Formal

noncomputable def focusChildSeries : IntegerSeries :=
  fun n => 2 * exponentialSeriesExp focusTreeSeries n - exponentialSeriesOne n - focusTreeSeries n

theorem focus_tree_series_shift : focusTreeSeries = seriesShift focusChildSeries := by
  funext n
  cases n with
  | zero => exact focus_tree_series_zero
  | succ n => exact focus_tree_series_equation n

theorem pointed_cone_series_zero : pointedConeSeries 0 = 0 := rfl

theorem pointed_cone_series_shift_identity :
    pointedConeSeries = seriesShift (fun n => 2 * flatGraphSeries n - exponentialSeriesOne n) := by
  funext n
  cases n with
  | zero => exact pointed_cone_series_zero
  | succ n => exact pointed_cone_series_shift n

noncomputable def actualFlatTau : IntegerSeries :=
  exponentialSeriesCompose focusTreeSeries pointedConeSeries

theorem actual_flat_tau_zero : actualFlatTau 0 = 0 :=
  (exponential_compose_zero _ _).trans focus_tree_series_zero

/-- The actual flat graph counts, not just a recursively generated sequence,
are the exponential of the substituted tree content at every order. -/
theorem actual_flat_series_exponential : flatGraphSeries = exponentialSeriesExp actualFlatTau := by
  funext n
  rw [flat_graph_series_composition, focus_forest_series_as_exp, exponential_exp_compose]
  rfl

theorem actual_flat_tau_graft :
    actualFlatTau = exponentialSeriesProduct pointedConeSeries
      (fun n => 2 * exponentialSeriesExp actualFlatTau n - exponentialSeriesOne n - actualFlatTau n) := by
  have substituted := congrArg (fun outer => exponentialSeriesCompose outer pointedConeSeries)
    focus_tree_series_shift
  rw [exponential_compose_shift _ _ pointed_cone_series_zero] at substituted
  change actualFlatTau = exponentialSeriesProduct pointedConeSeries
    (exponentialSeriesCompose focusChildSeries pointedConeSeries) at substituted
  have branches : exponentialSeriesCompose focusChildSeries pointedConeSeries =
      fun n => 2 * exponentialSeriesExp actualFlatTau n - exponentialSeriesOne n - actualFlatTau n := by
    unfold focusChildSeries
    rw [exponential_compose_subtract, exponential_compose_subtract, exponential_compose_scale,
      exponential_exp_compose, exponential_compose_one]
    rfl
  rw [branches] at substituted
  exact substituted

theorem exponential_product_shift_left (first second : IntegerSeries) :
    exponentialSeriesProduct (seriesShift first) second =
      seriesShift (exponentialSeriesProduct first second) := by
  rw [← exponential_variable_product first, exponential_product_associative, exponential_variable_product]

theorem actual_flat_tau_shift_identity : actualFlatTau = seriesShift (flatSeriesRight actualFlatTau) := by
  have graft := actual_flat_tau_graft
  rw [pointed_cone_series_shift_identity, actual_flat_series_exponential,
    exponential_product_shift_left] at graft
  exact graft

theorem actual_flat_tau_equation (n : Nat) :
    actualFlatTau (n + 1) = (n + 1 : Nat) * flatSeriesRight actualFlatTau n := by
  exact congrArg (fun series : IntegerSeries => series (n + 1)) actual_flat_tau_shift_identity

/-- The actual graph family satisfies the complete coefficient system;
no prefix agreement or unproved species substitution is used. -/
theorem actual_flat_coefficient_system : FlatCoefficientSystem actualFlatTau flatGraphSeries :=
  ⟨actual_flat_tau_zero, actual_flat_series_exponential, actual_flat_tau_equation⟩

theorem actual_flat_series_unique : actualFlatTau = flatSeriesTau ∧ flatGraphSeries = flatSeriesCount :=
  flat_coefficient_system_unique _ _ actual_flat_coefficient_system

theorem flat_number_coefficient_solution (n : Nat) : (FlatNumber n : Int) = flatSeriesCount n :=
  congrArg (fun series : IntegerSeries => series n) actual_flat_series_unique.2

theorem actual_flat_first_coefficients :
    FlatNumber 0 = 1 ∧ FlatNumber 1 = 1 ∧ FlatNumber 2 = 7 ∧
      FlatNumber 3 = 97 ∧ FlatNumber 4 = 2057 := by
  have zero := flat_number_coefficient_solution 0
  have first := flat_number_coefficient_solution 1
  have second := flat_number_coefficient_solution 2
  have third := flat_number_coefficient_solution 3
  have fourth := flat_number_coefficient_solution 4
  rw [flat_series_count_zero] at zero
  have counts := flat_series_first_coefficients
  omega

theorem actual_flat_next_coefficients :
    FlatNumber 5 = 59081 ∧ FlatNumber 6 = 2146195 ∧ FlatNumber 7 = 94400349 := by
  have fifth := flat_number_coefficient_solution 5
  have sixth := flat_number_coefficient_solution 6
  have seventh := flat_number_coefficient_solution 7
  have counts := flat_series_next_coefficients
  omega

end ReducibleFlow.Formal


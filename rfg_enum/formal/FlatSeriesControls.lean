module
public import ExponentialSeriesCoefficients
import all Init.Data.List.Sort.Basic

@[expose] public section

namespace ReducibleFlow.Formal

/-- Numerical coefficients of the proved unique coefficient system.
Identification with the actual flat-graph family is a separate bridge. -/
theorem flat_series_first_coefficients :
    flatSeriesCount 1 = 1 ∧ flatSeriesCount 2 = 7 ∧ flatSeriesCount 3 = 97 ∧ flatSeriesCount 4 = 2057 := by
  cbv
  decide

set_option maxHeartbeats 1600000 in
theorem flat_series_next_coefficients :
    flatSeriesCount 5 = 59081 ∧ flatSeriesCount 6 = 2146195 ∧ flatSeriesCount 7 = 94400349 := by
  cbv
  decide

end ReducibleFlow.Formal


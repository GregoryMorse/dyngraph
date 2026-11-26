module
public import ReturnArithmeticCertificates

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace ReducibleFlow.Formal

noncomputable def ReturnLeafNumber (n : Nat) : Nat :=
  finiteCardinality (return_leaf_graphs_finite (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩)

theorem return_leaf_number_split (n : Nat) :
    ReturnLeafNumber n = FlatNumber n + ChainMarkedFlatNumber n :=
  return_leaf_count_split (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

noncomputable def actualReturnLeafSeries : IntegerSeries := fun n => (ReturnLeafNumber n : Int)

theorem actual_return_leaf_series_split :
    actualReturnLeafSeries = fun n => flatGraphSeries n + actualMarkedFlatSeries n := by
  funext n
  change (ReturnLeafNumber n : Int) = (FlatNumber n : Int) + (ChainMarkedFlatNumber n : Int)
  rw [return_leaf_number_split, Int.natCast_add]

theorem actual_marked_flat_series_quotient :
    actualMarkedFlatSeries = exponentialUnitQuotient
      (returnSeriesDenominator actualFlatTau) (returnSeriesNumerator actualFlatTau) :=
  exponential_unit_quotient_unique _ _ _ (return_denominator_unit _ actual_flat_tau_zero)
    actual_marked_flat_denominator_identity


theorem actual_return_number_coefficient_solution (n : Nat) :
    (ReturnLeafNumber n : Int) = returnCoefficientCount n := by
  have split := congrArg (fun series : IntegerSeries => series n) actual_return_leaf_series_split
  rw [actual_marked_flat_series_quotient, actual_flat_series_unique.1,
    actual_flat_series_unique.2] at split
  exact split

end ReducibleFlow.Formal


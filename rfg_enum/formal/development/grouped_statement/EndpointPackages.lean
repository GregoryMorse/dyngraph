module
public import EndpointModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem compiled_reach_nat_native : compiledReachNat=numericReachableEvaluate := by
  funext a p o
  simp only [compiledReachNat, compiled_cycle_reachable_native, Int.toNat_natCast]

theorem co_run_native (pointed : Bool) (fuel : Nat) :
    coRun pointed fuel=(if pointed then numericPointedCoReachEvaluateFuel fuel else numericCoReachSinkEvaluateFuel fuel) := by
  induction fuel with
  | zero => cases pointed <;> rfl
  | succ fuel ih =>
    cases pointed with
    | false =>
      change coRun false fuel=numericCoReachSinkEvaluateFuel fuel at ih
      change coreachSinkProfileTransitionCell (coRun false fuel) compiledReachNat=
        coreachSinkProfileTransitionCell (numericCoReachSinkEvaluateFuel fuel) numericReachableEvaluate
      rw [compiled_reach_nat_native, ih]
    | true =>
      change coRun true fuel=numericPointedCoReachEvaluateFuel fuel at ih
      change pointedCoreachProfileTransitionCell (coRun true fuel) compiledReachNat=
        pointedCoreachProfileTransitionCell (numericPointedCoReachEvaluateFuel fuel) numericReachableEvaluate
      rw [compiled_reach_nat_native, ih]

theorem compiled_co_native (pointed : Bool) (a p o : NumericCycleProfile) :
    compiledCo pointed a p o=(if pointed then numericPointedCoReachEvaluate a p o else numericCoReachSinkEvaluate a p o) := by
  unfold compiledCo
  rw [co_run_native, cycle_mass_eq]
  cases pointed <;> rfl

theorem compiled_co_sum_native (pointed : Bool) (a p : NumericCycleProfile) :
    compiledCoSum pointed a p=(if pointed then numericPointedCoReachNativeSum a p else numericCoReachSinkNativeSum a p) := by
  unfold compiledCoSum
  cases pointed with
  | false =>
    have callbacks : compiledCo false a p=numericCoReachSinkEvaluate a p :=
      funext (fun o => compiled_co_native false a p o)
    simp only [Bool.false_eq_true, ite_false, cycle_mass_eq, callbacks, numericCoReachSinkNativeSum]
  | true =>
    have callbacks : compiledCo true a p=numericPointedCoReachEvaluate a p :=
      funext (fun o => compiled_co_native true a p o)
    simp only [ite_true, cycle_mass_eq, callbacks, numericPointedCoReachNativeSum]

theorem compiled_endpoint_fixed_source (loops : Bool) (p : NumericCycleProfile) :
    compiledEndpointFixed false loops p=oeisSourceSinkFixedNative p *
      (if loops then 2^numericCycleProfileCycleCount p else 1) := by
  unfold compiledEndpointFixed
  simp only [Bool.false_eq_true, ite_false, cycle_mass_eq, cycle_count_eq, Nat.add_zero,
    compiled_co_sum_native, oeisSourceSinkFixedNative]
  by_cases empty : numericCycleProfileWeight p=0
  · rw [if_pos empty, if_pos empty, numeric_coreach_sink_native_sum_empty _ _ empty]
  · rw [if_neg empty, if_neg empty, Nat.mul_comm 2]

theorem compiled_endpoint_fixed_pointed (loops : Bool) (p : NumericCycleProfile) :
    compiledEndpointFixed true loops p=oeisPointedExitFixedWithLoops loops p := by
  unfold compiledEndpointFixed oeisPointedExitFixedWithLoops oeisPointedExitFixedNative
  simp only [ite_true, compiled_cycle_header_native, compiled_co_sum_native, cycle_count_eq]

theorem compiled_endpoint_numerator_source (n : Nat) :
    compiledEndpointNumerator false false n=oeisSourceSinkOrbitNumerator n := by
  unfold compiledEndpointNumerator oeisSourceSinkOrbitNumerator
  rw [cycle_partition_sum n (fun p => arithmeticCycleClassWeight p * oeisSourceSinkFixedNative p)]
  simp only [compiled_endpoint_fixed_source, Bool.false_eq_true, ite_false, Nat.mul_one]

theorem compiled_endpoint_numerator_pointed (loops : Bool) (n : Nat) :
    compiledEndpointNumerator true loops n=oeisPointedExitOrbitNumerator loops n := by
  unfold compiledEndpointNumerator oeisPointedExitOrbitNumerator
  rw [cycle_partition_sum n (fun p => arithmeticCycleClassWeight p * oeisPointedExitFixedWithLoops loops p)]
  simp only [compiled_endpoint_fixed_pointed]

theorem compiled_endpoint_numerator_loopy_source (n : Nat) :
    compiledEndpointNumerator false true n=oeisLoopySourceSinkOrbitNumerator n := by
  unfold compiledEndpointNumerator oeisLoopySourceSinkOrbitNumerator
  rw [cycle_partition_sum n (fun p => arithmeticCycleClassWeight p * oeisLoopySourceSinkFixedNative p)]
  simp only [compiled_endpoint_fixed_source, ite_true, oeisLoopySourceSinkFixedNative]

/-- Exact numerator identity for both endpoint families and both loop policies.
It specifies the literal quotient and proves integrality before division. -/
theorem compiled_endpoint_numerator_exact (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : compiledEndpointNumerator pointed loops (n-2)=
      endpointOrbitCount pointed loops n h t*(n-2).factorial := by
  have ordinary (family : (Fin n → Fin n → Prop) → Prop) :
      Nat.card (Quotient (rootExitFamilySetoid h t family))=
        (rootExitGraphFamilyOrbitListing (finListing n) h t family).elements.length :=
    listing_nat_card _
  cases pointed with
  | false =>
    cases loops with
    | false =>
      rw [compiled_endpoint_numerator_source]
      have counted := oeis_source_sink_orbit_numerator_exact (finListing n) h t different
      rw [fin_listing_length, native_factorial_eq] at counted
      exact counted.trans (congrArg (fun a => a*(n-2).factorial) (ordinary _).symm)
    | true =>
      rw [compiled_endpoint_numerator_loopy_source]
      have counted := oeis_loopy_source_sink_orbit_numerator_exact (finListing n) h t different
      rw [fin_listing_length, native_factorial_eq] at counted
      exact counted.trans (congrArg (fun a => a*(n-2).factorial) (ordinary _).symm)
  | true =>
    rw [compiled_endpoint_numerator_pointed]
    have counted := oeis_pointed_exit_orbit_numerator_exact (finListing n) loops h t different
    rw [fin_listing_length, native_factorial_eq] at counted
    cases loops <;> exact counted.trans (congrArg (fun a => a*(n-2).factorial) (ordinary _).symm)

/-- No endpoint population is replaced by a mere recognition procedure. -/
theorem compiled_endpoint_orbit_count (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : endpointOrbitCount pointed loops n h t=
      compiledEndpointNumerator pointed loops (n-2)/(n-2).factorial := by
  rw [compiled_endpoint_numerator_exact pointed loops n h t different,
    Nat.mul_div_cancel _ (Nat.factorial_pos _)]

#print axioms compiled_co_native
#print axioms compiled_endpoint_numerator_source
#print axioms compiled_endpoint_numerator_pointed
#print axioms compiled_endpoint_numerator_exact
#print axioms compiled_endpoint_orbit_count
end ReducibleFlow.Statement

module
public import OrbitModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem compiled_cycle_header_native (p : NumericCycleProfile) :
    compiledCycleTable (.header p)=(numericFixedHeaderEvaluate p : Int) := by
  rw [compiled_cycle_table_eq]
  exact congrArg Int.ofNat (numeric_fixed_header_evaluate_model p).symm

theorem compiled_cycle_reachable_native (a p o : NumericCycleProfile) :
    compiledCycleTable (.reachable a p o)=(numericReachableEvaluate a p o : Int) := by
  rw [compiled_cycle_table_eq]
  exact congrArg Int.ofNat (numeric_reachable_evaluate_model a p o).symm

theorem compiled_cycle_rooted_native (p : NumericCycleProfile) :
    compiledCycleRooted p=oeisRootedFixedNative p := by
  unfold compiledCycleRooted oeisRootedFixedNative compiledCycleReach
  simp only [compiled_cycle_header_native, compiled_cycle_reachable_native, cycle_mass_eq]

theorem compiled_cycle_fixed_rooted (loops : Bool) (p : NumericCycleProfile) :
    compiledCycleFixed (.rooted loops) p=oeisRootedFixedWithLoops loops p := by
  unfold compiledCycleFixed oeisRootedFixedWithLoops
  rw [compiled_cycle_rooted_native, cycle_count_eq]

theorem compiled_cycle_fixed_source_strong (strong : Bool) (p : NumericCycleProfile) :
    compiledCycleFixed (if strong then .strong else .source) p=oeisSourceStrongFixedNative strong p := by
  cases strong with
  | false =>
    unfold compiledCycleFixed compiledCycleReach oeisSourceStrongFixedNative oeisSourceFixedNative
    simp only [Bool.false_eq_true, ite_false, compiled_cycle_reachable_native, cycle_mass_eq]
  | true =>
    simp only [ite_true, compiledCycleFixed, compiled_cycle_header_native,
      Int.toNat_natCast, oeisSourceStrongFixedNative]

theorem cycle_partition_from_vector (n : Nat) (vector : ArithmeticPartitionVector n)
    (weight : arithmeticPartitionVectorWeight n vector=n) :
    cyclePartitionNumericProfile n (arithmeticPartitionVectorAsPartition n vector weight)=
      arithmeticPartitionNumericProfile n vector := rfl

theorem cycle_partition_sum (n : Nat) (weight : NumericCycleProfile → Nat) :
    ((oeisArithmeticCyclePartitionListing n).elements.map
      (fun partition => weight (cyclePartitionNumericProfile n partition))).sum=
    ((arithmeticPartitionVectors n n).map (fun vector => weight (arithmeticPartitionNumericProfile n vector))).sum := by
  unfold oeisArithmeticCyclePartitionListing
  simp only [List.map_map, Function.comp_def, cycle_partition_from_vector]
  rw [←List.attach_map_val (l := arithmeticPartitionVectors n n)]

theorem compiled_cycle_numerator_rooted (loops : Bool) (n : Nat) :
    compiledCycleNumerator (.rooted loops) n=oeisRootedOrbitNumerator loops n := by
  unfold compiledCycleNumerator oeisRootedOrbitNumerator
  rw [cycle_partition_sum n (fun p => arithmeticCycleClassWeight p * oeisRootedFixedWithLoops loops p)]
  simp only [compiled_cycle_fixed_rooted]

theorem compiled_cycle_numerator_source_strong (strong : Bool) (n : Nat) :
    compiledCycleNumerator (if strong then .strong else .source) n=oeisSourceStrongOrbitNumerator strong n := by
  unfold compiledCycleNumerator oeisSourceStrongOrbitNumerator
  rw [cycle_partition_sum n (fun p => arithmeticCycleClassWeight p * oeisSourceStrongFixedNative strong p)]
  simp only [compiled_cycle_fixed_source_strong]

/-- The actual all-orders unlabeled count, with an exact factorial division. -/
theorem compiled_cycle_orbit_count (kind : CycleFamily) (n : Nat) (h : Fin n) :
    cycleOrbitCount kind n h=compiledCycleNumerator kind (n-1)/(n-1).factorial := by
  have ordinary (family : (Fin n → Fin n → Prop) → Prop) :
      Nat.card (Quotient (rootedFamilySetoid h family))=
        (rootedGraphFamilyOrbitListing (finListing n) h family).elements.length :=
    listing_nat_card _
  cases kind with
  | rooted loops =>
    rw [compiled_cycle_numerator_rooted]
    have counted := rooted_graph_cycle_partition_burnside (finListing n) h
      (oeisOriginalRootedOrbitPredicate loops h) (oeis_rooted_orbit_family_stable (finListing n) loops h)
    rw [oeis_rooted_partition_sum_model, root_fixing_cycle_partition_size, fin_listing_length,
      native_factorial_eq] at counted
    cases loops <;> exact (ordinary _).trans counted
  | source =>
    have counted := oeis_source_strong_orbit_burnside (finListing n) false h
    rw [fin_listing_length, native_factorial_eq] at counted
    rw [show compiledCycleNumerator .source (n-1)=oeisSourceStrongOrbitNumerator false (n-1) from
      compiled_cycle_numerator_source_strong false (n-1)]
    exact (ordinary _).trans counted
  | strong =>
    have counted := oeis_source_strong_orbit_burnside (finListing n) true h
    rw [fin_listing_length, native_factorial_eq] at counted
    rw [show compiledCycleNumerator .strong (n-1)=oeisSourceStrongOrbitNumerator true (n-1) from
      compiled_cycle_numerator_source_strong true (n-1)]
    exact (ordinary _).trans counted

/-- The division in Burnside is exact, including the singleton graph. -/
theorem compiled_cycle_numerator_divisible (kind : CycleFamily) (n : Nat) :
    n.factorial ∣ compiledCycleNumerator kind n := by
  cases kind with
  | rooted loops =>
    rw [compiled_cycle_numerator_rooted, ←native_factorial_eq]
    simpa only [fin_listing_length, Nat.add_sub_cancel] using
      oeis_rooted_orbit_divisibility (finListing (n+1)) loops (0 : Fin (n+1))
  | source =>
    rw [show compiledCycleNumerator .source n=oeisSourceStrongOrbitNumerator false n from
      compiled_cycle_numerator_source_strong false n, ←native_factorial_eq]
    exact Nat.dvd_of_mod_eq_zero (oeis_source_strong_orbit_remainder_zero false n)
  | strong =>
    rw [show compiledCycleNumerator .strong n=oeisSourceStrongOrbitNumerator true n from
      compiled_cycle_numerator_source_strong true n, ←native_factorial_eq]
    exact Nat.dvd_of_mod_eq_zero (oeis_source_strong_orbit_remainder_zero true n)

#print axioms compiled_cycle_orbit_count
#print axioms compiled_cycle_numerator_divisible
end ReducibleFlow.Statement

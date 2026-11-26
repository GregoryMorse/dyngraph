module
public import OeisSourceStrongOrbitFamilies
public import OeisRootedOrbitBurnside
public import ActualSourceFixedInventoryFormula
public import ActualStrongRootFixedFormula

@[expose] public section

/-! Entire S/W Burnside sums with the existing complete arithmetic cycle
listing, exact class weights and terminating numeric table evaluations. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def oeisSourceStrongOriginalOrbitPredicate (strong : Bool) (h : V) : (V → V → Prop) → Prop :=
  match strong with
  | false => fun E => Loopless E ∧ RootedSource h E
  | true => fun E => Strong E ∧ Loopless E ∧ T1T2Collapse E h

def oeisSourceFixedNative (profile : NumericCycleProfile) : Int :=
  arithmeticProfileInventorySum (numericCycleProfileWeight profile)
    (fun output => (numericReachableEvaluate unitPoolNumericProfile profile output : Int))

theorem oeis_source_fixed_native_model (profile : NumericCycleProfile) :
    oeisSourceFixedNative profile =
      numericInventorySum profile (fun inventory => (numericEquivariantReachableTable unitPoolNumericProfile profile inventory : Int)) := by
  have callbacks : (fun output => (numericReachableEvaluate unitPoolNumericProfile profile output : Int)) =
      (fun output => (numericEquivariantReachableTable unitPoolNumericProfile profile output.multiplicity : Int)) := by
    funext output
    rw [numeric_reachable_evaluate_model]
  unfold oeisSourceFixedNative
  rw [callbacks, arithmetic_profile_inventory_sum_model (numericCycleProfileWeight profile)
    (fun inventory => (numericEquivariantReachableTable unitPoolNumericProfile profile inventory : Int)),
    ← numeric_reachable_inventory_sum_arithmetic]

theorem oeis_unit_pool_numeric_profile :
    actualPermutationNumericProfile unitListing sourceRootPoolPermutation = unitPoolNumericProfile := by
  apply oeis_numeric_cycle_profile_ext
  · rfl
  · exact actual_unit_pool_numeric_inventory

def oeisSourceStrongFixedNative (strong : Bool) (profile : NumericCycleProfile) : Nat :=
  if strong then numericFixedHeaderEvaluate profile else (oeisSourceFixedNative profile).toNat

theorem oeis_source_strong_orbit_family_stable (vertices : FiniteListing V) (strong : Bool) (h : V) :
    RootedRelabelingStable h (oeisSourceStrongOriginalOrbitPredicate strong h) := by
  cases strong with
  | false => exact rooted_loopless_family_stable h _ (rooted_source_family_stable vertices h)
  | true => exact strong_rooted_family_stable vertices h

theorem oeis_source_strong_fixed_model (vertices : FiniteListing V) (strong : Bool)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (oeisSourceStrongOriginalOrbitPredicate strong h) permutation).elements.length =
      oeisSourceStrongFixedNative strong (actualPermutationNumericProfile
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed)) := by
  cases strong with
  | false =>
    have counted := actual_source_numeric_fixed_count vertices h permutation fixed
    rw [oeis_unit_pool_numeric_profile, ← oeis_source_fixed_native_model] at counted
    exact (congrArg Int.toNat counted).trans (Int.toNat_natCast _).symm
  | true =>
    exact (actual_strong_rooted_numeric_fixed_count vertices h permutation fixed).trans
      (numeric_fixed_header_evaluate_model _).symm

def oeisSourceStrongOrbitNumerator (strong : Bool) (n : Nat) : Nat :=
  ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
    arithmeticCycleClassWeight (cyclePartitionNumericProfile n partition) *
      oeisSourceStrongFixedNative strong (cyclePartitionNumericProfile n partition))).sum

theorem oeis_source_strong_partition_fixed_model (vertices : FiniteListing V) (strong : Bool) (h : V)
    (partition : CyclePartition (markedComplementListing vertices (fun v => v = h)).elements.length) :
    rootFixingCyclePartitionFixedCount vertices h (oeisSourceStrongOriginalOrbitPredicate strong h) partition =
      oeisSourceStrongFixedNative strong (cyclePartitionNumericProfile _ partition) := by
  let cycleClass := (rootFixingCycleClassPartitionLabels vertices h).backward partition
  let labels := finiteTagImageRepresentative (rootFixingCycleInventory vertices h) cycleClass
  have inventory : rootFixingCycleInventory vertices h labels = partition.val :=
    finite_tag_image_representative_tag (rootFixingCycleInventory vertices h) cycleClass
  have profile : actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation labels.val h labels.property) = cyclePartitionNumericProfile _ partition := by
    apply oeis_numeric_cycle_profile_ext
    · rfl
    · exact inventory
  exact (oeis_source_strong_fixed_model vertices strong labels.val h labels.property).trans
    (congrArg (oeisSourceStrongFixedNative strong) profile)

theorem oeis_source_strong_partition_sum_model (vertices : FiniteListing V) (strong : Bool) (h : V) :
    ((rootFixingCyclePartitionListing vertices h).elements.map (fun partition =>
      permutationCycleInventoryWeight (markedComplementListing vertices (fun v => v = h)) partition.val *
        rootFixingCyclePartitionFixedCount vertices h (oeisSourceStrongOriginalOrbitPredicate strong h) partition)).sum =
      oeisSourceStrongOrbitNumerator strong (markedComplementListing vertices (fun v => v = h)).elements.length := by
  apply weighted_sum_relabel (rootFixingCyclePartitionListing vertices h)
    (oeisArithmeticCyclePartitionListing _) (LabelIso.identity _)
  intro partition
  rw [oeis_source_strong_partition_fixed_model]
  exact congrArg (fun weight => weight * oeisSourceStrongFixedNative strong (cyclePartitionNumericProfile _ partition))
    (permutation_inventory_weight_of_profile_size _ (cyclePartitionNumericProfile _ partition)
      (cycle_partition_numeric_profile_weight _ partition).symm)

theorem oeis_source_strong_orbit_numerator_exact (vertices : FiniteListing V) (strong : Bool) (h : V) :
    oeisSourceStrongOrbitNumerator strong (vertices.elements.length - 1) =
      (rootedGraphFamilyOrbitListing vertices h (oeisSourceStrongOriginalOrbitPredicate strong h)).elements.length *
        Factorial (vertices.elements.length - 1) := by
  have grouped := (rooted_graph_cycle_class_sum vertices h _ (oeis_source_strong_orbit_family_stable vertices strong h)).trans
    ((rooted_graph_cycle_partition_sum vertices h _).trans (oeis_source_strong_partition_sum_model vertices strong h))
  rw [root_fixing_cycle_partition_size] at grouped
  have counted := rooted_graph_family_burnside_sum vertices h _ (oeis_source_strong_orbit_family_stable vertices strong h)
  rw [root_fixing_label_iso_listing_factorial] at counted
  exact grouped.symm.trans counted

theorem oeis_source_strong_orbit_burnside (vertices : FiniteListing V) (strong : Bool) (h : V) :
    (rootedGraphFamilyOrbitListing vertices h (oeisSourceStrongOriginalOrbitPredicate strong h)).elements.length =
      oeisSourceStrongOrbitNumerator strong (vertices.elements.length - 1) / Factorial (vertices.elements.length - 1) := by
  have counted := rooted_graph_cycle_partition_burnside vertices h _ (oeis_source_strong_orbit_family_stable vertices strong h)
  rw [oeis_source_strong_partition_sum_model, root_fixing_cycle_partition_size] at counted
  exact counted

def oeisSourceStrongOrbitNative (strong : Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => oeisSourceStrongOrbitNumerator strong n / Factorial n

theorem oeis_source_strong_orbit_remainder_zero (strong : Bool) (n : Nat) :
    oeisSourceStrongOrbitNumerator strong n % Factorial n = 0 := by
  have counted := oeis_source_strong_orbit_numerator_exact (finListing (n + 1)) strong ⟨0, Nat.zero_lt_succ n⟩
  rw [fin_listing_length, Nat.add_sub_cancel] at counted
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨_, counted.trans (Nat.mul_comm _ _)⟩

end ReducibleFlow.Formal


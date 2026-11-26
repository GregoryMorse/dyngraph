module
public import OeisRootedOrbitFamilies
public import NumericTableEvaluatorModels
public import EquivariantRootedNumericVectorFormula
public import ArithmeticPermutationClassWeights

@[expose] public section

/-! Graph-free native cycle partitions and the actual fixed-R sum.
Every recursive W/A value is supplied by the existing terminating evaluator. -/
namespace ReducibleFlow.Formal

def oeisArithmeticCyclePartitionListing (n : Nat) : FiniteListing (CyclePartition n) where
  elements := (arithmeticPartitionVectors n n).attach.map (fun vector =>
    arithmeticPartitionVectorAsPartition n vector.val
      (arithmetic_partition_vectors_sound n n vector.val vector.property))
  nodup := by
    have attached : (arithmeticPartitionVectors n n).attach.Nodup := by
      apply List.Pairwise.of_map (S := fun a b => a ≠ b) Subtype.val
        (fun _ _ different same => different (congrArg Subtype.val same))
      change ((arithmeticPartitionVectors n n).attach.map (fun x => id x.val)).Nodup
      rw [List.attach_map_val, List.map_id]
      exact arithmetic_partition_vectors_nodup n n
    apply nodup_map_on attached
    intro first _ second _ same
    apply Subtype.ext
    exact arithmetic_partition_vector_inventory_injective n first.val second.val (congrArg Subtype.val same)
  complete partition := by
    apply List.mem_map.mpr
    let vector := arithmeticPartitionInventoryVector n partition.val
    have member : vector ∈ arithmeticPartitionVectors n n := cycle_partition_arithmetic_enumeration n partition
    refine ⟨⟨vector, member⟩, List.mem_attach _ _, ?_⟩
    apply Subtype.ext
    exact arithmetic_partition_inventory_vector_roundtrip n partition.val partition.property.1 partition.property.2.1

def oeisRootedFixedNative (profile : NumericCycleProfile) : Int :=
  ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
    numericCycleSelectionBinomial profile selected *
      (numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) : Int) *
      arithmeticProfileInventorySum (numericCycleProfileWeight (numericCycleRemainderProfile profile selected))
        (fun output => (numericReachableEvaluate (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
          (numericCycleRemainderProfile profile selected) output : Int)))).sum

theorem oeis_rooted_fixed_source_zero_guard (profile : NumericCycleProfile) :
    ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
      if numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) = 0 then 0 else
        numericCycleSelectionBinomial profile selected *
          (numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) : Int) *
          arithmeticProfileInventorySum (numericCycleProfileWeight (numericCycleRemainderProfile profile selected))
            (fun output => (numericReachableEvaluate (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
              (numericCycleRemainderProfile profile selected) output : Int)))).sum = oeisRootedFixedNative profile := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  by_cases zero : numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) = 0
  · rw [ite_eq_left zero, zero, Int.natCast_zero, Int.mul_zero, Int.zero_mul]
  · rw [ite_eq_right zero]

theorem oeis_rooted_fixed_native_model (profile : NumericCycleProfile) :
    oeisRootedFixedNative profile = numericRootedFixedTable profile := by
  unfold numericRootedFixedTable
  rw [numeric_cycle_vector_arithmetic_integer_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  dsimp only [oeisRootedFixedNative, numericRootedFixedProfileTerm]
  rw [numeric_fixed_header_evaluate_model]
  have callbacks : (fun output =>
      (numericReachableEvaluate (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
        (numericCycleRemainderProfile profile selected) output : Int)) =
        (fun output => (numericEquivariantReachableTable
          (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
          (numericCycleRemainderProfile profile selected) output.multiplicity : Int)) := by
    funext output
    rw [numeric_reachable_evaluate_model]
  rw [callbacks, arithmetic_profile_inventory_sum_model
    (numericCycleProfileWeight (numericCycleRemainderProfile profile selected))
    (fun inventory => (numericEquivariantReachableTable
      (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
      (numericCycleRemainderProfile profile selected) inventory : Int)),
    ← numeric_reachable_inventory_sum_arithmetic]
  exact Int.mul_assoc _ _ _

theorem oeis_numeric_cycle_profile_ext {first second : NumericCycleProfile}
    (bounds : first.bound = second.bound) (counts : first.multiplicity = second.multiplicity) : first = second := by
  cases first
  cases second
  cases bounds
  cases counts
  rfl

def oeisRootedFixedWithLoops (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  (oeisRootedFixedNative profile).toNat * (if loops then 2 ^ (numericCycleProfileCycleCount profile + 1) else 1)

def oeisRootedOrbitNumerator (loops : Bool) (n : Nat) : Nat :=
  ((oeisArithmeticCyclePartitionListing n).elements.map (fun partition =>
    arithmeticCycleClassWeight (cyclePartitionNumericProfile n partition) *
      oeisRootedFixedWithLoops loops (cyclePartitionNumericProfile n partition))).sum

def oeisRootedOrbitNative (loops : Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => oeisRootedOrbitNumerator loops n / Factorial n

end ReducibleFlow.Formal


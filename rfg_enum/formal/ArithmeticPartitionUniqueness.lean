module
public import ArithmeticPartitionInventories
public import NumericConvolutionProfileInvariance

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem arithmetic_partition_vectors_nodup (bound weight : Nat) :
    (arithmeticPartitionVectors bound weight).Nodup := by
  induction bound generalizing weight with
  | zero =>
    by_cases emptyWeight : weight = 0
    · rw [arithmeticPartitionVectors, if_pos emptyWeight]
      exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · rw [arithmeticPartitionVectors, if_neg emptyWeight]
      exact List.nodup_nil
  | succ bound ih =>
    change ((List.range (weight + 1)).flatMap (fun count =>
      if count * (bound + 1) ≤ weight then
        (arithmeticPartitionVectors bound (weight - count * (bound + 1))).map (fun smaller => (smaller, count))
      else [])).Nodup
    apply flatMap_nodup_on (List.nodup_range)
    · intro count
      by_cases allowed : count * (bound + 1) ≤ weight
      · rw [if_pos allowed]
        apply nodup_map_on (ih (weight - count * (bound + 1)))
        intro first _ second _ same
        exact congrArg Prod.fst same
      · rw [if_neg allowed]
        exact List.nodup_nil
    · intro first _ second _ distinct x xMember y yMember same
      by_cases firstAllowed : first * (bound + 1) ≤ weight
      · rw [if_pos firstAllowed] at xMember
        by_cases secondAllowed : second * (bound + 1) ≤ weight
        · rw [if_pos secondAllowed] at yMember
          obtain ⟨left, _, leftEq⟩ := List.mem_map.mp xMember
          obtain ⟨right, _, rightEq⟩ := List.mem_map.mp yMember
          exact distinct (congrArg Prod.snd (leftEq.trans (same.trans rightEq.symm)))
        · rw [if_neg secondAllowed] at yMember
          exact False.elim (List.not_mem_nil yMember)
      · rw [if_neg firstAllowed] at xMember
        exact False.elim (List.not_mem_nil xMember)

theorem arithmetic_partition_vector_inventory_injective (bound : Nat)
    (first second : ArithmeticPartitionVector bound)
    (same : arithmeticPartitionVectorInventory bound first = arithmeticPartitionVectorInventory bound second) :
    first = second := by
  induction bound with
  | zero => cases first; cases second; rfl
  | succ bound ih =>
    rcases first with ⟨left, firstCount⟩
    rcases second with ⟨right, secondCount⟩
    have counts : firstCount = secondCount := by
      simpa [arithmeticPartitionVectorInventory] using congrFun same (bound + 1)
    have smaller : arithmeticPartitionVectorInventory bound left = arithmeticPartitionVectorInventory bound right := by
      funext length
      by_cases bounded : length ≤ bound
      · have different : length ≠ bound + 1 := by omega
        simpa only [arithmeticPartitionVectorInventory, if_neg different] using congrFun same length
      · exact (arithmetic_partition_vector_inventory_above bound left length (by omega)).trans
          (arithmetic_partition_vector_inventory_above bound right length (by omega)).symm
    exact Prod.ext (ih left right smaller) counts

def arithmeticPartitionVectorAsPartition (size : Nat) (vector : ArithmeticPartitionVector size)
    (exactWeight : arithmeticPartitionVectorWeight size vector = size) : CyclePartition size :=
  ⟨arithmeticPartitionVectorInventory size vector,
    arithmetic_partition_vector_inventory_zero size vector,
    arithmetic_partition_vector_inventory_above size vector,
    (arithmetic_partition_vector_inventory_weight size vector).trans exactWeight⟩

theorem arithmetic_partition_equal_inventory_equal_weight (firstSize secondSize : Nat)
    (first : ArithmeticPartitionVector firstSize) (second : ArithmeticPartitionVector secondSize)
    (firstWeight : arithmeticPartitionVectorWeight firstSize first = firstSize)
    (secondWeight : arithmeticPartitionVectorWeight secondSize second = secondSize)
    (same : arithmeticPartitionVectorInventory firstSize first = arithmeticPartitionVectorInventory secondSize second) :
    firstSize = secondSize := by
  let left := arithmeticPartitionVectorAsPartition firstSize first firstWeight
  let right := arithmeticPartitionVectorAsPartition secondSize second secondWeight
  have weights := numeric_cycle_profile_weight_invariant
    (cyclePartitionNumericProfile firstSize left) (cyclePartitionNumericProfile secondSize right) same
  exact (cycle_partition_numeric_profile_weight firstSize left).symm.trans
    (weights.trans (cycle_partition_numeric_profile_weight secondSize right))

theorem arithmetic_inventory_candidates_nodup (bound : Nat) : (arithmeticInventoryCandidates bound).Nodup := by
  apply flatMap_nodup_on (List.nodup_range)
  · intro size
    apply nodup_map_on (arithmetic_partition_vectors_nodup size size)
    intro first _ second _ same
    exact arithmetic_partition_vector_inventory_injective size first second same
  · intro firstSize _ secondSize _ distinct x xMember y yMember same
    obtain ⟨first, firstMember, firstEq⟩ := List.mem_map.mp xMember
    obtain ⟨second, secondMember, secondEq⟩ := List.mem_map.mp yMember
    exact distinct (arithmetic_partition_equal_inventory_equal_weight firstSize secondSize first second
      (arithmetic_partition_vectors_sound firstSize firstSize first firstMember)
      (arithmetic_partition_vectors_sound secondSize secondSize second secondMember)
      (firstEq.trans (same.trans secondEq.symm)))

end ReducibleFlow.Formal


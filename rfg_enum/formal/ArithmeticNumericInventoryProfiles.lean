module
public import NumericFiniteCoefficientCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def arithmeticPartitionNumericProfile (bound : Nat) (vector : ArithmeticPartitionVector bound) : NumericCycleProfile where
  bound := bound
  multiplicity := arithmeticPartitionVectorInventory bound vector
  zero := arithmetic_partition_vector_inventory_zero bound vector
  outside := arithmetic_partition_vector_inventory_above bound vector

theorem arithmetic_partition_numeric_profile_weight (bound : Nat) (vector : ArithmeticPartitionVector bound) :
    numericCycleProfileWeight (arithmeticPartitionNumericProfile bound vector) =
      arithmeticPartitionVectorWeight bound vector :=
  arithmetic_partition_vector_inventory_weight bound vector

def arithmeticNumericInventoryProfiles (bound : Nat) : List NumericCycleProfile :=
  (List.range (bound + 1)).flatMap (fun size =>
    (arithmeticPartitionVectors size size).map (arithmeticPartitionNumericProfile size))

theorem arithmetic_numeric_inventory_profiles_inventory (bound : Nat) :
    (arithmeticNumericInventoryProfiles bound).map NumericCycleProfile.multiplicity =
      arithmeticInventoryCandidates bound := by
  unfold arithmeticNumericInventoryProfiles arithmeticInventoryCandidates
  rw [List.map_flatMap]
  apply congrArg (fun value => (List.range (bound + 1)).flatMap value)
  funext size
  rw [List.map_map]
  rfl

theorem arithmetic_numeric_inventory_profiles_sound (bound : Nat) (profile : NumericCycleProfile)
    (member : profile ∈ arithmeticNumericInventoryProfiles bound) : numericCycleProfileWeight profile ≤ bound := by
  obtain ⟨size, sizeMember, profileMember⟩ := List.mem_flatMap.mp member
  obtain ⟨vector, vectorMember, same⟩ := List.mem_map.mp profileMember
  rw [← same, arithmetic_partition_numeric_profile_weight,
    arithmetic_partition_vectors_sound size size vector vectorMember]
  have limit := List.mem_range.mp sizeMember
  omega

def arithmeticProfileInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((arithmeticNumericInventoryProfiles bound).map weight).sum

theorem arithmetic_profile_inventory_sum_model (bound : Nat) (weight : (Nat → Nat) → Int) :
    arithmeticProfileInventorySum bound (fun profile => weight profile.multiplicity) =
      arithmeticInventorySum bound weight := by
  unfold arithmeticProfileInventorySum arithmeticInventorySum
  rw [← arithmetic_numeric_inventory_profiles_inventory, List.map_map]
  rfl

theorem arithmetic_profile_inventory_sum_congr (bound : Nat) (first second : NumericCycleProfile → Int)
    (same : ∀ profile, profile ∈ arithmeticNumericInventoryProfiles bound → first profile = second profile) :
    arithmeticProfileInventorySum bound first = arithmeticProfileInventorySum bound second :=
  congrArg List.sum (List.map_congr_left same)

end ReducibleFlow.Formal


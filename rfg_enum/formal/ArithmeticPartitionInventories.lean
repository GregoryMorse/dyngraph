module
public import ArithmeticPartitionEnumeration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def arithmeticPartitionVectorInventory : (bound : Nat) → ArithmeticPartitionVector bound → Nat → Nat
  | 0, _, _ => 0
  | bound + 1, vector, length =>
    if length = bound + 1 then vector.snd else arithmeticPartitionVectorInventory bound vector.fst length

def arithmeticPartitionInventoryVector : (bound : Nat) → (Nat → Nat) → ArithmeticPartitionVector bound
  | 0, _ => ()
  | bound + 1, inventory => (arithmeticPartitionInventoryVector bound inventory, inventory (bound + 1))

theorem arithmetic_partition_vector_inventory_zero (bound : Nat) (vector : ArithmeticPartitionVector bound) :
    arithmeticPartitionVectorInventory bound vector 0 = 0 := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
    have nonzero : 0 ≠ bound + 1 := by omega
    rw [arithmeticPartitionVectorInventory, if_neg nonzero]
    exact ih vector.fst

theorem arithmetic_partition_vector_inventory_above (bound : Nat) (vector : ArithmeticPartitionVector bound)
    (length : Nat) (above : bound < length) : arithmeticPartitionVectorInventory bound vector length = 0 := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
    have different : length ≠ bound + 1 := by omega
    rw [arithmeticPartitionVectorInventory, if_neg different]
    exact ih vector.fst (by omega)

theorem arithmetic_partition_vector_inventory_weight (bound : Nat) (vector : ArithmeticPartitionVector bound) :
    cyclePartitionWeight bound (arithmeticPartitionVectorInventory bound vector) =
      arithmeticPartitionVectorWeight bound vector := by
  induction bound with
  | zero =>
    change NatPrefixSum 1 (fun length => length * 0) = 0
    rw [nat_prefix_sum_succ, nat_prefix_sum_zero]
  | succ bound ih =>
    rcases vector with ⟨smaller, count⟩
    change NatPrefixSum (bound + 1 + 1)
      (fun length => length * arithmeticPartitionVectorInventory (bound + 1) (smaller, count) length) =
        arithmeticPartitionVectorWeight bound smaller + count * (bound + 1)
    rw [nat_prefix_sum_succ]
    have front : NatPrefixSum (bound + 1)
        (fun length => length * arithmeticPartitionVectorInventory (bound + 1) (smaller, count) length) =
      cyclePartitionWeight bound (arithmeticPartitionVectorInventory bound smaller) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro length _
      have different : length.val ≠ bound + 1 := by have limit := length.isLt; omega
      simp only [arithmeticPartitionVectorInventory, if_neg different]
    rw [front, ih]
    simp [arithmeticPartitionVectorInventory, Nat.mul_comm]

theorem arithmetic_partition_decoded_inventory_at (bound : Nat) (inventory : Nat → Nat)
    (length : Nat) (positive : 0 < length) (bounded : length ≤ bound) :
    arithmeticPartitionVectorInventory bound (arithmeticPartitionInventoryVector bound inventory) length =
      inventory length := by
  induction bound with
  | zero => omega
  | succ bound ih =>
    by_cases last : length = bound + 1
    · subst length
      simp [arithmeticPartitionInventoryVector, arithmeticPartitionVectorInventory]
    · change (if length = bound + 1 then inventory (bound + 1) else
        arithmeticPartitionVectorInventory bound (arithmeticPartitionInventoryVector bound inventory) length) = inventory length
      rw [if_neg last]
      exact ih (by omega)

theorem arithmetic_partition_inventory_vector_roundtrip (bound : Nat) (inventory : Nat → Nat)
    (zero : inventory 0 = 0) (outside : ∀ length, bound < length → inventory length = 0) :
    arithmeticPartitionVectorInventory bound (arithmeticPartitionInventoryVector bound inventory) = inventory := by
  funext length
  by_cases atZero : length = 0
  · subst length
    exact (arithmetic_partition_vector_inventory_zero bound _).trans zero.symm
  · by_cases bounded : length ≤ bound
    · exact arithmetic_partition_decoded_inventory_at bound inventory length (by omega) bounded
    · exact (arithmetic_partition_vector_inventory_above bound _ length (by omega)).trans (outside length (by omega)).symm

theorem cycle_partition_arithmetic_vector_weight (size : Nat) (parts : CyclePartition size) :
    arithmeticPartitionVectorWeight size (arithmeticPartitionInventoryVector size parts.val) = size := by
  have weight := arithmetic_partition_vector_inventory_weight size (arithmeticPartitionInventoryVector size parts.val)
  rw [arithmetic_partition_inventory_vector_roundtrip size parts.val parts.property.1 parts.property.2.1] at weight
  exact weight.symm.trans parts.property.2.2

theorem cycle_partition_arithmetic_enumeration (size : Nat) (parts : CyclePartition size) :
    arithmeticPartitionInventoryVector size parts.val ∈ arithmeticPartitionVectors size size :=
  arithmetic_partition_vectors_complete size size _ (cycle_partition_arithmetic_vector_weight size parts)

def arithmeticInventoryCandidates (bound : Nat) : List (Nat → Nat) :=
  (List.range (bound + 1)).flatMap (fun size =>
    (arithmeticPartitionVectors size size).map (arithmeticPartitionVectorInventory size))

theorem arithmetic_inventory_candidates_complete (bound size : Nat) (bounded : size ≤ bound)
    (parts : CyclePartition size) : parts.val ∈ arithmeticInventoryCandidates bound := by
  apply List.mem_flatMap.mpr
  refine ⟨size, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨arithmeticPartitionInventoryVector size parts.val,
    cycle_partition_arithmetic_enumeration size parts,
    arithmetic_partition_inventory_vector_roundtrip size parts.val parts.property.1 parts.property.2.1⟩

theorem arithmetic_inventory_candidates_sound (bound : Nat) (inventory : Nat → Nat)
    (member : inventory ∈ arithmeticInventoryCandidates bound) :
    ∃ size : Nat, size ≤ bound ∧ ∃ parts : CyclePartition size, parts.val = inventory := by
  obtain ⟨size, sizeMember, inventoryMember⟩ := List.mem_flatMap.mp member
  obtain ⟨vector, vectorMember, same⟩ := List.mem_map.mp inventoryMember
  let parts : CyclePartition size := ⟨arithmeticPartitionVectorInventory size vector,
    arithmetic_partition_vector_inventory_zero size vector,
    arithmetic_partition_vector_inventory_above size vector,
    (arithmetic_partition_vector_inventory_weight size vector).trans
      (arithmetic_partition_vectors_sound size size vector vectorMember)⟩
  exact ⟨size, by have limit := List.mem_range.mp sizeMember; omega, parts, same⟩

theorem arithmetic_inventory_candidates_mem_iff (bound : Nat) (inventory : Nat → Nat) :
    inventory ∈ arithmeticInventoryCandidates bound ↔
      ∃ size : Nat, size ≤ bound ∧ ∃ parts : CyclePartition size, parts.val = inventory :=
  ⟨arithmetic_inventory_candidates_sound bound inventory, fun ⟨size, bounded, parts, same⟩ =>
    same ▸ arithmetic_inventory_candidates_complete bound size bounded parts⟩

theorem numeric_inventory_support_arithmetic_candidates (profile : NumericCycleProfile) (inventory : Nat → Nat)
    (member : inventory ∈ numericInventorySupport profile) :
    inventory ∈ arithmeticInventoryCandidates (numericCycleProfileWeight profile) :=
  (arithmetic_inventory_candidates_mem_iff _ _).mpr
    (numeric_inventory_support_integer_partition_bound profile inventory member)

end ReducibleFlow.Formal


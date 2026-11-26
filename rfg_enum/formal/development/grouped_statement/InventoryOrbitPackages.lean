module
public import InventoryOrbitModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

theorem cycle_partition_sum_eq (n : Nat) (weight : NumericCycleProfile → Nat) :
    cyclePartitionSum n weight =
      ((arithmeticPartitionVectors n n).map
        (fun vector => weight (arithmeticPartitionNumericProfile n vector))).sum := by
  unfold cyclePartitionSum
  rw [listing_sum (oeisArithmeticCyclePartitionListing n)]
  exact cycle_partition_sum n weight

theorem inventory_reach_sum_eq (pools vertices : NumericCycleProfile) :
    inventoryReachSum pools vertices = compiledCycleReach pools vertices := by
  simp only [inventoryReachSum, compiledCycleReach, partition_inventory_sum_eq, inventory_table_eq]

theorem inventory_rooted_eq (p : NumericCycleProfile) : inventoryRooted p = compiledCycleRooted p := by
  unfold inventoryRooted
  rw [cycle_split_eq]
  unfold compiledCycleRooted
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  simp only [inventory_reach_sum_eq, inventory_table_eq, Int.mul_assoc]

theorem inventory_fixed_eq (kind : CycleFamily) (p : NumericCycleProfile) :
    inventoryFixed kind p = compiledCycleFixed kind p := by
  cases kind <;> simp only [inventoryFixed, compiledCycleFixed, inventory_rooted_eq,
    inventory_reach_sum_eq, inventory_table_eq]

theorem inventory_numerator_eq (kind : CycleFamily) (n : Nat) :
    inventoryNumerator kind n = compiledCycleNumerator kind n := by
  simp only [inventoryNumerator, compiledCycleNumerator, cycle_partition_sum_eq, inventory_fixed_eq]

/-- Rooted, source, and fixed-root strong isomorphism classes, not a proxy population. -/
theorem inventory_orbit_count (kind : CycleFamily) (n : Nat) (h : Fin n) :
    cycleOrbitCount kind n h = inventoryNumerator kind (n-1)/(n-1).factorial := by
  rw [inventory_numerator_eq]
  exact compiled_cycle_orbit_count kind n h

theorem inventory_numerator_divisible (kind : CycleFamily) (n : Nat) :
    n.factorial ∣ inventoryNumerator kind n := by
  rw [inventory_numerator_eq]
  exact compiled_cycle_numerator_divisible kind n

#print axioms inventory_orbit_count
#print axioms inventory_numerator_divisible
end ReducibleFlow.Statement

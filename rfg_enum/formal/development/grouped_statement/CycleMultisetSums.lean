module
public import CycleMultisetBridge

/-! Shared sums over ordinary partitions, independent of a particular listing. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

attribute [local instance] cycle_inventory_finite cycle_partition_finite

/-- Sum once over each cycle inventory of the specified mass. -/
def cycleInventorySum (n : Nat) (weight : CycleInventory → Int) : Int :=
  populationSum (fun p : {p : CycleInventory // cycleInventoryMass p = n} => weight p.val)

/-- Sum over all output inventories of mass at most the specified input bound. -/
def cycleInventoryBoundedSum (bound : Nat) (weight : CycleInventory → Int) : Int :=
  ((List.range (bound + 1)).map (fun n => cycleInventorySum n weight)).sum

/-- Exact transport of the finite sum along both inverse partition maps. -/
theorem cycle_inventory_sum_partition (n : Nat) (weight : CycleInventory → Int) :
    cycleInventorySum n weight = populationSum (fun parts : CyclePartition n =>
      weight (numericCycleMultiset (cyclePartitionNumericProfile n parts))) := by
  classical
  letI := Fintype.ofFinite {p : CycleInventory // cycleInventoryMass p = n}
  letI := Fintype.ofFinite (CyclePartition n)
  unfold cycleInventorySum populationSum
  exact Fintype.sum_equiv (cycleInventoryPartitionEquiv n) _ _ (by
    intro p
    exact congrArg (fun q => weight q.val) ((cycleInventoryPartitionEquiv n).left_inv p).symm)

/-- Every bounded sum agrees with the old canonical profile enumeration.
The new weight is a function of the mathematical inventory, not its support bound. -/
theorem cycle_inventory_bounded_sum_partition (bound : Nat) (weight : CycleInventory → Int) :
    cycleInventoryBoundedSum bound weight = partitionInventorySum bound (fun p =>
      weight (numericCycleMultiset p)) := by
  unfold cycleInventoryBoundedSum partitionInventorySum
  exact congrArg List.sum (List.map_congr_left (fun n _ => cycle_inventory_sum_partition n weight))

#print axioms cycle_inventory_sum_partition
#print axioms cycle_inventory_bounded_sum_partition
end ReducibleFlow.Statement

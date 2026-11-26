module
public import PopulationSums
public import OeisRootedOrbitArithmetic

/-! Enumeration-independent sums over ordinary integer partitions.
Only finiteness is imported into the mathematical statement. The particular
recursive partition-vector enumeration remains on the proof side. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Integer partitions of a fixed mass form a finite mathematical population. -/
theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by
  classical
  let listing := oeisArithmeticCyclePartitionListing n
  letI : Fintype (CyclePartition n) := Fintype.ofList listing.elements listing.complete
  infer_instance

attribute [local instance] cycle_partition_finite

/-- Sum once over each integer partition of every mass at most the bound.
The weight's input has that mass as its canonical support bound. -/
def partitionInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)))).sum

theorem partition_inventory_single_sum (size : Nat) (weight : NumericCycleProfile → Int) :
    populationSum (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)) =
      ((arithmeticPartitionVectors size size).map
        (fun vector => weight (arithmeticPartitionNumericProfile size vector))).sum := by
  rw [listing_sum (oeisArithmeticCyclePartitionListing size)]
  unfold oeisArithmeticCyclePartitionListing
  simp only [List.map_map, Function.comp_def]
  change (((arithmeticPartitionVectors size size).attach.map
    (fun vector => weight (arithmeticPartitionNumericProfile size vector.val)))).sum = _
  rw [← List.attach_map_val (l := arithmeticPartitionVectors size size)]

/-- Exact reindexing; no coefficient or graph semantics is changed. -/
theorem partition_inventory_sum_eq (bound : Nat) (weight : NumericCycleProfile → Int) :
    partitionInventorySum bound weight = arithmeticProfileInventorySum bound weight := by
  unfold partitionInventorySum arithmeticProfileInventorySum arithmeticNumericInventoryProfiles
  simp only [partition_inventory_single_sum, List.map_flatMap, List.map_map,
    Function.comp_def]
  generalize List.range (bound+1) = sizes
  induction sizes with
  | nil => rfl
  | cons size sizes ih =>
    simpa only [List.map_cons, List.flatMap_cons, List.sum_cons, List.sum_append] using
      congrArg (fun total =>
        ((arithmeticPartitionVectors size size).map
          (fun vector => weight (arithmeticPartitionNumericProfile size vector))).sum + total) ih

end ReducibleFlow.Statement

namespace ReducibleFlow.Formal
/-- Both data fields of the canonical partition profile; the other fields are proofs. -/
theorem publication_inventory_partition_fields (n : Nat) (parts : CyclePartition n) :
    (cyclePartitionNumericProfile n parts).bound=n ∧
      (cyclePartitionNumericProfile n parts).multiplicity=parts.val := ⟨rfl,rfl⟩
end ReducibleFlow.Formal

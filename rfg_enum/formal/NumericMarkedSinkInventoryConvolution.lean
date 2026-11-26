module
public import NumericMarkedReturnCoreCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

open Classical

noncomputable def numericMarkedSinkInventoryCoefficient (unmarked marked : NumericCycleProfile)
    (inventory markedInventory unmarkedInventory : Nat → Nat) : Int :=
  if addOrbitInventories markedInventory unmarkedInventory = inventory then
    AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) markedInventory) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight unmarked) (numericCycleProfileWeight marked)
        unmarked.multiplicity markedInventory : Nat)
  else 0

noncomputable def numericMarkedSinkInventoryConvolution (unmarked marked : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum marked (fun markedInventory => numericInventorySum unmarked (fun unmarkedInventory =>
    (numericEquivariantBlockTable marked markedInventory : Int) *
      (numericEquivariantAcyclicTable unmarked unmarkedInventory : Int) *
        numericMarkedSinkInventoryCoefficient unmarked marked inventory markedInventory unmarkedInventory))

theorem equivariant_marked_sink_coefficient_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marks : InvariantPredicate permutation) (inventory markedInventory unmarkedInventory : Nat → Nat) :
    equivariantInventoryMarkedSinkCoefficient vertices permutation marks inventory markedInventory unmarkedInventory =
      numericMarkedSinkInventoryCoefficient (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) inventory markedInventory unmarkedInventory := by
  unfold equivariantInventoryMarkedSinkCoefficient numericMarkedSinkInventoryCoefficient
    actualUnmarkedNumericProfile actualMarkedNumericProfile complementInvariantPredicate
  simp only [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]

theorem equivariant_marked_sink_inventory_convolution_numeric (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) (inventory : Nat → Nat) :
    equivariantMarkedSinkInventoryConvolution vertices permutation marks inventory =
      numericMarkedSinkInventoryConvolution (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) inventory := by
  let leftVertices := subtypeListing vertices marks.val
  let rightVertices := subtypeListing vertices (fun vertex => ¬ marks.val vertex)
  let leftPermutation := invariantSubsetPermutation permutation marks
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)
  let leftProfile := actualMarkedNumericProfile vertices permutation marks
  let rightProfile := actualUnmarkedNumericProfile vertices permutation marks
  let weight := fun markedInventory unmarkedInventory : Nat → Nat =>
    (numericEquivariantBlockTable leftProfile markedInventory : Int) *
      (numericEquivariantAcyclicTable rightProfile unmarkedInventory : Int) *
        numericMarkedSinkInventoryCoefficient rightProfile leftProfile inventory markedInventory unmarkedInventory
  have values := congrArg List.sum (List.map_congr_left
    (l := (equivariantPartitionInventorySupportListing leftVertices leftPermutation).elements)
    (fun leftInventory _ => congrArg List.sum (List.map_congr_left
      (l := (equivariantPartitionInventorySupportListing rightVertices rightPermutation).elements)
      (fun rightInventory _ => by
        have leftCount := actual_equivariant_block_table_numeric leftVertices leftPermutation leftInventory.val
        have rightCount := actual_equivariant_acyclic_table_numeric rightVertices rightPermutation rightInventory.val
        have coefficient := equivariant_marked_sink_coefficient_numeric vertices permutation marks inventory
          leftInventory.val rightInventory.val
        exact congr (congrArg Int.mul
          (congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int)) leftCount))
            (congrArg (fun count : Nat => (count : Int)) rightCount))) coefficient))))
  have rightSums := congrArg List.sum (List.map_congr_left
    (l := (equivariantPartitionInventorySupportListing leftVertices leftPermutation).elements)
    (fun leftInventory _ => actual_numeric_inventory_sum_model rightVertices rightPermutation
      (weight leftInventory.val)))
  have leftSum := actual_numeric_inventory_sum_model leftVertices leftPermutation
    (fun markedInventory => numericInventorySum rightProfile (weight markedInventory))
  exact values.trans (rightSums.trans leftSum)

theorem actual_numeric_marked_sink_inventory_recurrence (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) (inventory : Nat → Nat) :
    numericEquivariantMarkedAcyclicTable (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) inventory =
      numericMarkedSinkInventoryConvolution (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) inventory :=
  (actual_equivariant_marked_acyclic_table_numeric vertices permutation marks inventory).symm.trans
    ((equivariant_fixed_marked_sink_inventory_convolution vertices permutation marks inventory).trans
      (equivariant_marked_sink_inventory_convolution_numeric vertices permutation marks inventory))

end ReducibleFlow.Formal


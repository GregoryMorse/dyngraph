module
public import NumericMarkedInventorySummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def numericMarkedReturnCoreTable (unmarked marked : NumericCycleProfile) : Int :=
  numericMarkedSaturatedInventorySum unmarked marked (numericEquivariantMarkedReachableTable unmarked marked)

theorem numeric_marked_return_core_table_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marks : InvariantPredicate permutation) (unmarked marked : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marks.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)) = unmarked.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marks.val)
      (invariantSubsetPermutation permutation marks) = marked.multiplicity) :
    EquivariantMarkedReturnCoreNumber vertices permutation marks = numericMarkedReturnCoreTable unmarked marked := by
  apply (equivariant_marked_return_core_inventory_sum vertices permutation marks).trans
  have values := congrArg List.sum (List.map_congr_left
    (l := (equivariantMarkedPartitionInventorySupportListing vertices permutation marks).elements)
    (fun inventory _ => numeric_equivariant_marked_reachable_table_model vertices permutation marks
      unmarked marked sameUnmarked sameMarked inventory.val))
  exact values.trans (numeric_marked_saturated_inventory_sum_model vertices permutation marks
    unmarked marked sameUnmarked sameMarked (numericEquivariantMarkedReachableTable unmarked marked))

theorem actual_numeric_marked_return_core_table_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) :
    EquivariantMarkedReturnCoreNumber vertices permutation marks =
      numericMarkedReturnCoreTable (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) :=
  numeric_marked_return_core_table_model vertices permutation marks _ _ rfl rfl

theorem numeric_marked_return_core_table_profile_invariant
    (firstUnmarked secondUnmarked firstMarked secondMarked : NumericCycleProfile)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (sameMarked : firstMarked.multiplicity = secondMarked.multiplicity) :
    numericMarkedReturnCoreTable firstUnmarked firstMarked =
      numericMarkedReturnCoreTable secondUnmarked secondMarked :=
  (numeric_marked_return_core_table_model (numericMarkedProfileVertexListing firstUnmarked firstMarked)
    (numericMarkedProfilePermutation firstUnmarked firstMarked) (numericMarkedProfileMarks firstUnmarked firstMarked)
    firstUnmarked firstMarked (numeric_marked_profile_unmarked_inventory firstUnmarked firstMarked)
    (numeric_marked_profile_marked_inventory firstUnmarked firstMarked)).symm.trans
      (numeric_marked_return_core_table_model (numericMarkedProfileVertexListing firstUnmarked firstMarked)
        (numericMarkedProfilePermutation firstUnmarked firstMarked) (numericMarkedProfileMarks firstUnmarked firstMarked)
        secondUnmarked secondMarked ((numeric_marked_profile_unmarked_inventory firstUnmarked firstMarked).trans sameUnmarked)
        ((numeric_marked_profile_marked_inventory firstUnmarked firstMarked).trans sameMarked))

theorem numeric_marked_return_core_table_realization (unmarked marked : NumericCycleProfile) :
    numericMarkedReturnCoreTable unmarked marked =
      EquivariantMarkedReturnCoreNumber (numericMarkedProfileVertexListing unmarked marked)
        (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked) :=
  (numeric_marked_return_core_table_model (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked)
    unmarked marked (numeric_marked_profile_unmarked_inventory unmarked marked)
    (numeric_marked_profile_marked_inventory unmarked marked)).symm

end ReducibleFlow.Formal


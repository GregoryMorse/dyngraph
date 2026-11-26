module
public import NumericOrdinarySelectionRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

abbrev NumericMarkedSaturatedInventorySupport (unmarked marked : NumericCycleProfile) :=
  EquivariantMarkedPartitionInventorySupport (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked)

noncomputable def numericMarkedSaturatedInventorySupportListing (unmarked marked : NumericCycleProfile) :
    FiniteListing (NumericMarkedSaturatedInventorySupport unmarked marked) :=
  equivariantMarkedPartitionInventorySupportListing (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked)

noncomputable def numericMarkedSaturatedInventorySum (unmarked marked : NumericCycleProfile)
    (weight : (Nat → Nat) → Int) : Int :=
  ((numericMarkedSaturatedInventorySupportListing unmarked marked).elements.map
    (fun inventory => weight inventory.val)).sum

theorem numeric_marked_saturated_inventory_sum_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation)
    (unmarked marked : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marks.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marks)) = unmarked.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marks.val)
      (invariantSubsetPermutation permutation marks) = marked.multiplicity)
    (weight : (Nat → Nat) → Int) :
    ((equivariantMarkedPartitionInventorySupportListing vertices permutation marks).elements.map
      (fun inventory => weight inventory.val)).sum = numericMarkedSaturatedInventorySum unmarked marked weight := by
  let labels := numericMarkedProfileSourceLabels vertices permutation marks unmarked marked sameUnmarked sameMarked
  let commutes := numeric_marked_profile_source_labels_commutes vertices permutation marks unmarked marked sameUnmarked sameMarked
  let compatible := numeric_marked_profile_source_labels_marks vertices permutation marks unmarked marked sameUnmarked sameMarked
  let inventories := equivariantMarkedInventorySupportRelabelLabels vertices
    (numericMarkedProfileVertexListing unmarked marked) labels permutation
    (numericMarkedProfilePermutation unmarked marked) commutes marks
    (numericMarkedProfileMarks unmarked marked) compatible
  exact weighted_sum_relabel_integer (equivariantMarkedPartitionInventorySupportListing vertices permutation marks)
    (numericMarkedSaturatedInventorySupportListing unmarked marked) inventories
    (fun inventory => weight inventory.val) (fun inventory => weight inventory.val) (fun _ => rfl)

theorem actual_numeric_marked_saturated_inventory_sum_model (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marks : InvariantPredicate permutation) (weight : (Nat → Nat) → Int) :
    ((equivariantMarkedPartitionInventorySupportListing vertices permutation marks).elements.map
      (fun inventory => weight inventory.val)).sum =
      numericMarkedSaturatedInventorySum (actualUnmarkedNumericProfile vertices permutation marks)
        (actualMarkedNumericProfile vertices permutation marks) weight :=
  numeric_marked_saturated_inventory_sum_model vertices permutation marks _ _ rfl rfl weight

theorem numeric_marked_saturated_inventory_sum_profile_invariant
    (firstUnmarked secondUnmarked firstMarked secondMarked : NumericCycleProfile)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (sameMarked : firstMarked.multiplicity = secondMarked.multiplicity) (weight : (Nat → Nat) → Int) :
    numericMarkedSaturatedInventorySum firstUnmarked firstMarked weight =
      numericMarkedSaturatedInventorySum secondUnmarked secondMarked weight :=
  numeric_marked_saturated_inventory_sum_model (numericMarkedProfileVertexListing firstUnmarked firstMarked)
    (numericMarkedProfilePermutation firstUnmarked firstMarked) (numericMarkedProfileMarks firstUnmarked firstMarked)
    secondUnmarked secondMarked ((numeric_marked_profile_unmarked_inventory firstUnmarked firstMarked).trans sameUnmarked)
    ((numeric_marked_profile_marked_inventory firstUnmarked firstMarked).trans sameMarked) weight

end ReducibleFlow.Formal


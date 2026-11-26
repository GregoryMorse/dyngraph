module
public import NumericMarkedProfileSourceLabels

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def numericEquivariantMarkedAcyclicTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  EquivariantFixedMarkedSinkInventoryNumber (numericMarkedProfileVertexListing unmarked marked)
    (numericMarkedProfilePermutation unmarked marked) (numericMarkedProfileMarks unmarked marked) inventory

/-- The marked A table uses the one fixed header cell as its root pool. -/
noncomputable def numericEquivariantMarkedReachableTable (unmarked marked : NumericCycleProfile) (inventory : Nat → Nat) : Int :=
  EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
    (numericMarkedProfileVertexListing unmarked marked) (numericMarkedProfilePermutation unmarked marked)
    (numericMarkedProfileMarks unmarked marked) inventory

theorem numeric_equivariant_marked_acyclic_table_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (unmarkedProfile markedProfile : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marked.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) = unmarkedProfile.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marked.val)
      (invariantSubsetPermutation permutation marked) = markedProfile.multiplicity) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory =
      numericEquivariantMarkedAcyclicTable unmarkedProfile markedProfile inventory :=
  equivariant_fixed_marked_sink_inventory_number_relabel vertices (numericMarkedProfileVertexListing unmarkedProfile markedProfile)
    (numericMarkedProfileSourceLabels vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked)
    permutation (numericMarkedProfilePermutation unmarkedProfile markedProfile)
    (numeric_marked_profile_source_labels_commutes vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked)
    marked (numericMarkedProfileMarks unmarkedProfile markedProfile)
    (numeric_marked_profile_source_labels_marks vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked) inventory

theorem numeric_equivariant_marked_reachable_table_model (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (unmarkedProfile markedProfile : NumericCycleProfile)
    (sameUnmarked : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ marked.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation marked)) = unmarkedProfile.multiplicity)
    (sameMarked : PermutationOrbitInventory (subtypeListing vertices marked.val)
      (invariantSubsetPermutation permutation marked) = markedProfile.multiplicity) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation vertices permutation marked inventory =
      numericEquivariantMarkedReachableTable unmarkedProfile markedProfile inventory :=
  equivariant_marked_reachable_inventory_number_relabel unitListing sourceRootPoolPermutation
    vertices (numericMarkedProfileVertexListing unmarkedProfile markedProfile)
    (numericMarkedProfileSourceLabels vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked)
    permutation (numericMarkedProfilePermutation unmarkedProfile markedProfile)
    (numeric_marked_profile_source_labels_commutes vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked)
    marked (numericMarkedProfileMarks unmarkedProfile markedProfile)
    (numeric_marked_profile_source_labels_marks vertices permutation marked unmarkedProfile markedProfile sameUnmarked sameMarked) inventory

theorem actual_equivariant_marked_acyclic_table_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory =
      numericEquivariantMarkedAcyclicTable (actualUnmarkedNumericProfile vertices permutation marked)
        (actualMarkedNumericProfile vertices permutation marked) inventory :=
  numeric_equivariant_marked_acyclic_table_model vertices permutation marked
    (actualUnmarkedNumericProfile vertices permutation marked) (actualMarkedNumericProfile vertices permutation marked) rfl rfl inventory

theorem actual_equivariant_marked_reachable_table_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation vertices permutation marked inventory =
      numericEquivariantMarkedReachableTable (actualUnmarkedNumericProfile vertices permutation marked)
        (actualMarkedNumericProfile vertices permutation marked) inventory :=
  numeric_equivariant_marked_reachable_table_model vertices permutation marked
    (actualUnmarkedNumericProfile vertices permutation marked) (actualMarkedNumericProfile vertices permutation marked) rfl rfl inventory

theorem numeric_equivariant_marked_acyclic_table_profile_invariant (firstUnmarked secondUnmarked firstMarked secondMarked : NumericCycleProfile)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (sameMarked : firstMarked.multiplicity = secondMarked.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantMarkedAcyclicTable firstUnmarked firstMarked inventory =
      numericEquivariantMarkedAcyclicTable secondUnmarked secondMarked inventory :=
  numeric_equivariant_marked_acyclic_table_model (numericMarkedProfileVertexListing firstUnmarked firstMarked)
    (numericMarkedProfilePermutation firstUnmarked firstMarked) (numericMarkedProfileMarks firstUnmarked firstMarked)
    secondUnmarked secondMarked ((numeric_marked_profile_unmarked_inventory firstUnmarked firstMarked).trans sameUnmarked)
    ((numeric_marked_profile_marked_inventory firstUnmarked firstMarked).trans sameMarked) inventory

theorem numeric_equivariant_marked_reachable_table_profile_invariant (firstUnmarked secondUnmarked firstMarked secondMarked : NumericCycleProfile)
    (sameUnmarked : firstUnmarked.multiplicity = secondUnmarked.multiplicity)
    (sameMarked : firstMarked.multiplicity = secondMarked.multiplicity) (inventory : Nat → Nat) :
    numericEquivariantMarkedReachableTable firstUnmarked firstMarked inventory =
      numericEquivariantMarkedReachableTable secondUnmarked secondMarked inventory :=
  numeric_equivariant_marked_reachable_table_model (numericMarkedProfileVertexListing firstUnmarked firstMarked)
    (numericMarkedProfilePermutation firstUnmarked firstMarked) (numericMarkedProfileMarks firstUnmarked firstMarked)
    secondUnmarked secondMarked ((numeric_marked_profile_unmarked_inventory firstUnmarked firstMarked).trans sameUnmarked)
    ((numeric_marked_profile_marked_inventory firstUnmarked firstMarked).trans sameMarked) inventory

end ReducibleFlow.Formal


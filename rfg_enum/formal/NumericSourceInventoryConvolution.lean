module
public import NumericInventorySummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

variable {V : Type}

open Classical

noncomputable def numericSourceInventoryCoefficient (selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if addOrbitInventories leftInventory rightInventory = inventory then
    nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) leftInventory) *
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight selected) (numericCycleProfileWeight remainder)
        selected.multiplicity rightInventory : Nat)
  else 0

noncomputable def numericSourceInventoryConvolution (selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantBlockTable selected leftInventory : Int) *
      (numericEquivariantAcyclicTable remainder rightInventory : Int) *
      numericSourceInventoryCoefficient selected remainder inventory leftInventory rightInventory))

theorem equivariant_source_coefficient_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventorySourceCoefficient vertices permutation selected inventory leftInventory rightInventory =
      numericSourceInventoryCoefficient (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory leftInventory rightInventory := by
  unfold equivariantInventorySourceCoefficient numericSourceInventoryCoefficient
    actualMarkedNumericProfile actualUnmarkedNumericProfile complementInvariantPredicate
  simp only [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]

/-- Normalize the complete source convolution onto two numeric profiles,
retaining the full inventories, source-orbit sign and gcd edge kernel. -/
theorem equivariant_source_inventory_convolution_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory : Nat → Nat) :
    equivariantSourceInventoryConvolution vertices permutation selected inventory =
      numericSourceInventoryConvolution (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let left := actualPermutationNumericProfile leftVertices leftPermutation
  let right := actualPermutationNumericProfile rightVertices rightPermutation
  unfold equivariantSourceInventoryConvolution numericSourceInventoryConvolution
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model leftVertices leftPermutation (fun leftInventory =>
      numericInventorySum right (fun rightInventory =>
        (numericEquivariantBlockTable left leftInventory : Int) *
          (numericEquivariantAcyclicTable right rightInventory : Int) *
          numericSourceInventoryCoefficient left right inventory leftInventory rightInventory)))
  intro leftInventory _
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model rightVertices rightPermutation (fun rightInventory =>
      (numericEquivariantBlockTable left leftInventory.val : Int) *
        (numericEquivariantAcyclicTable right rightInventory : Int) *
        numericSourceInventoryCoefficient left right inventory leftInventory.val rightInventory))
  intro rightInventory _
  have leftCount := actual_equivariant_block_table_numeric leftVertices leftPermutation leftInventory.val
  have rightCount := actual_equivariant_acyclic_table_numeric rightVertices rightPermutation rightInventory.val
  have kernel := equivariant_source_coefficient_numeric vertices permutation selected inventory
    leftInventory.val rightInventory.val
  exact congr (congrArg Int.mul
    (congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int)) leftCount))
      (congrArg (fun count : Nat => (count : Int)) rightCount))) kernel

theorem actual_unmarked_numeric_weight_le (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) ≤ vertices.elements.length := by
  have total := actual_marked_pair_numeric_weight vertices permutation selected
  omega

theorem actual_unmarked_numeric_weight_lt_of_selected (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (nonempty : Nonempty {v // selected.val v}) :
    numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) < vertices.elements.length := by
  have positive : 0 < (subtypeListing vertices selected.val).elements.length := by
    by_cases present : 0 < (subtypeListing vertices selected.val).elements.length
    · exact present
    · have none := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos present)
      obtain ⟨vertex⟩ := nonempty
      have member := (subtypeListing vertices selected.val).complete vertex
      rw [none] at member
      cases member
  have weight : numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation selected) =
      (subtypeListing vertices selected.val).elements.length :=
    actual_permutation_numeric_profile_weight _ _
  have total := actual_marked_pair_numeric_weight vertices permutation selected
  omega

end ReducibleFlow.Formal


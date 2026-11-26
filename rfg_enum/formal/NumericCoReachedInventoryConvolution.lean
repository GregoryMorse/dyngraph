module
public import NumericCoReachSinkTableValues
public import NumericCombinedCycleProfiles
public import NumericFreeReturnFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

open Classical

noncomputable def numericCoReachedInventoryCoefficient (_selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      1
    else 0

noncomputable def numericCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantCoReachSinkTable pools selected leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory : Int) *
      numericCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))

theorem equivariant_coreached_coefficient_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventoryCoReachedCoefficient vertices permutation selected inventory leftInventory rightInventory =
      numericCoReachedInventoryCoefficient (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory leftInventory rightInventory := by
  unfold equivariantInventoryCoReachedCoefficient numericCoReachedInventoryCoefficient
  by_cases full : selected = allInvariantPredicate permutation
  · rw [if_pos full, if_pos ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mp full)]
  · have notzero : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) ≠ 0 :=
      fun zero => full ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mpr zero)
    rw [if_neg full, if_neg notzero]

/-- The actual proper co-reaching-support term is an E/A convolution.
Every selected vertex is retained in the complementary feeder profile. -/
theorem equivariant_coreached_inventory_convolution_numeric (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory : Nat → Nat) :
    equivariantCoReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory =
      numericCoReachedInventoryConvolution (actualPermutationNumericProfile pools poolPermutation)
        (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let left := actualPermutationNumericProfile leftVertices leftPermutation
  let right := actualPermutationNumericProfile rightVertices rightPermutation
  let poolProfile := actualPermutationNumericProfile pools poolPermutation
  unfold equivariantCoReachedInventoryConvolution numericCoReachedInventoryConvolution
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model leftVertices leftPermutation (fun leftInventory =>
      numericInventorySum right (fun rightInventory =>
        (numericEquivariantCoReachSinkTable poolProfile left leftInventory : Int) *
          (numericEquivariantReachableTable (numericCycleProfileSum poolProfile left) right rightInventory : Int) *
          numericCoReachedInventoryCoefficient left right inventory leftInventory rightInventory)))
  intro leftInventory _
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model rightVertices rightPermutation (fun rightInventory =>
      (numericEquivariantCoReachSinkTable poolProfile left leftInventory.val : Int) *
        (numericEquivariantReachableTable (numericCycleProfileSum poolProfile left) right rightInventory : Int) *
        numericCoReachedInventoryCoefficient left right inventory leftInventory.val rightInventory))
  intro rightInventory _
  have leftCount := actual_equivariant_coreach_sink_table_numeric pools poolPermutation leftVertices leftPermutation leftInventory.val
  have samePool : PermutationOrbitInventory (sumListing pools leftVertices) (poolPermutation.sum leftPermutation) =
      (numericCycleProfileSum poolProfile left).multiplicity := by
    funext length
    exact sum_permutation_orbit_inventory pools leftVertices poolPermutation leftPermutation length
  have rightCount := numeric_equivariant_reachable_table_model (sumListing pools leftVertices)
    (poolPermutation.sum leftPermutation) (numericCycleProfileSum poolProfile left) samePool
    rightVertices rightPermutation right rfl rightInventory.val
  have kernel := equivariant_coreached_coefficient_numeric vertices permutation selected inventory
    leftInventory.val rightInventory.val
  exact congr (congrArg Int.mul
    (congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int)) leftCount))
      (congrArg (fun count : Nat => (count : Int)) rightCount))) kernel

end ReducibleFlow.Formal


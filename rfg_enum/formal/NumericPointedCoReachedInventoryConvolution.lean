module
public import NumericPointedCoReachTableValues
public import NumericCombinedCycleProfiles
public import NumericFreeReturnFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

open Classical

noncomputable def numericPointedCoReachedInventoryCoefficient (_selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then 1 else 0

/-- Here `selected` includes the exit's singleton cycle. Its F cell is
indexed by the profile with that one distinguished cycle removed. -/
noncomputable def numericPointedCoReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericPointedCoReachTable pools (numericCycleProfileRemoveUnit selected) leftInventory : Int) *
      (numericEquivariantReachableTable (numericCycleProfileSum pools selected) remainder rightInventory : Int) *
      numericPointedCoReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))

theorem equivariant_pointed_coreached_coefficient_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventoryPointedCoReachedCoefficient vertices permutation selected inventory leftInventory rightInventory =
      numericPointedCoReachedInventoryCoefficient (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory leftInventory rightInventory := by
  unfold equivariantInventoryPointedCoReachedCoefficient numericPointedCoReachedInventoryCoefficient
  by_cases full : selected = allInvariantPredicate permutation
  · rw [if_pos full, if_pos ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mp full)]
  · have notzero : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) ≠ 0 :=
      fun zero => full ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mpr zero)
    rw [if_neg full, if_neg notzero]

theorem equivariant_pointed_coreached_inventory_convolution_numeric (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (exit : V) (fixed : permutation.forward exit = exit) (inside : selected.val exit)
    (inventory : Nat → Nat) :
    equivariantPointedCoReachedInventoryConvolution pools poolPermutation vertices permutation selected exit inventory =
      numericPointedCoReachedInventoryConvolution (actualPermutationNumericProfile pools poolPermutation)
        (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let left := actualPermutationNumericProfile leftVertices leftPermutation
  let right := actualPermutationNumericProfile rightVertices rightPermutation
  let poolProfile := actualPermutationNumericProfile pools poolPermutation
  unfold equivariantPointedCoReachedInventoryConvolution numericPointedCoReachedInventoryConvolution
  rw [dif_pos inside]
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model leftVertices leftPermutation (fun leftInventory =>
      numericInventorySum right (fun rightInventory =>
        (numericPointedCoReachTable poolProfile (numericCycleProfileRemoveUnit left) leftInventory : Int) *
          (numericEquivariantReachableTable (numericCycleProfileSum poolProfile left) right rightInventory : Int) *
          numericPointedCoReachedInventoryCoefficient left right inventory leftInventory rightInventory)))
  intro leftInventory _
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model rightVertices rightPermutation (fun rightInventory =>
      (numericPointedCoReachTable poolProfile (numericCycleProfileRemoveUnit left) leftInventory.val : Int) *
        (numericEquivariantReachableTable (numericCycleProfileSum poolProfile left) right rightInventory : Int) *
        numericPointedCoReachedInventoryCoefficient left right inventory leftInventory.val rightInventory))
  intro rightInventory _
  have leftCount := actual_pointed_coreach_table_numeric pools poolPermutation leftVertices leftPermutation
    ⟨exit, inside⟩ (Subtype.ext fixed) leftInventory.val
  have samePool : PermutationOrbitInventory (sumListing pools leftVertices) (poolPermutation.sum leftPermutation) =
      (numericCycleProfileSum poolProfile left).multiplicity := by
    funext length
    exact sum_permutation_orbit_inventory pools leftVertices poolPermutation leftPermutation length
  have rightCount := numeric_equivariant_reachable_table_model (sumListing pools leftVertices)
    (poolPermutation.sum leftPermutation) (numericCycleProfileSum poolProfile left) samePool
    rightVertices rightPermutation right rfl rightInventory.val
  have kernel := equivariant_pointed_coreached_coefficient_numeric vertices permutation selected inventory
    leftInventory.val rightInventory.val
  exact congr (congrArg Int.mul
    (congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int)) leftCount))
      (congrArg (fun count : Nat => (count : Int)) rightCount))) kernel

theorem equivariant_pointed_coreached_inventory_missing_exit (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (exit : V) (outside : ¬ selected.val exit) (inventory : Nat → Nat) :
    equivariantPointedCoReachedInventoryConvolution pools poolPermutation vertices permutation selected exit inventory = 0 := by
  unfold equivariantPointedCoReachedInventoryConvolution
  rw [dif_neg outside]

theorem actual_numeric_pointed_coreach_selection_recurrence (pools : FiniteListing P) (pool : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) (fixed : permutation.forward exit = exit)
    (inventory : Nat → Nat) :
    (numericPointedCoReachTable (actualPermutationNumericProfile pools pool)
      (numericCycleProfileRemoveUnit (actualPermutationNumericProfile vertices permutation)) inventory : Int) =
      (numericEquivariantReachableTable (actualPermutationNumericProfile pools pool)
        (actualPermutationNumericProfile vertices permutation) inventory : Int) -
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        if selected.val exit then
          numericPointedCoReachedInventoryConvolution (actualPermutationNumericProfile pools pool)
            (actualMarkedNumericProfile vertices permutation selected)
            (actualUnmarkedNumericProfile vertices permutation selected) inventory
        else 0)).sum := by
  have recurrence := equivariant_coreach_pointed_inventory_convolution pools pool vertices permutation exit fixed inventory
  rw [actual_pointed_coreach_table_numeric pools pool vertices permutation exit fixed inventory,
    actual_equivariant_reachable_table_numeric pools pool vertices permutation inventory] at recurrence
  refine recurrence.trans (congrArg (fun correction : Int =>
    (numericEquivariantReachableTable (actualPermutationNumericProfile pools pool)
      (actualPermutationNumericProfile vertices permutation) inventory : Int) - correction)
    (congrArg List.sum (List.map_congr_left ?_)))
  intro selected _
  by_cases inside : selected.val exit
  · rw [if_pos inside]
    exact equivariant_pointed_coreached_inventory_convolution_numeric pools pool vertices permutation selected exit fixed inside inventory
  · rw [if_neg inside]
    exact equivariant_pointed_coreached_inventory_missing_exit pools pool vertices permutation selected exit inside inventory

end ReducibleFlow.Formal


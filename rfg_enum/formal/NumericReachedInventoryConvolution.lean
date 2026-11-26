module
public import NumericSourceInventoryConvolution

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

open Classical

noncomputable def numericReachedInventoryCoefficient (selected remainder : NumericCycleProfile)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if numericCycleProfileWeight remainder = 0 then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight remainder) (numericCycleProfileWeight selected)
        remainder.multiplicity leftInventory : Nat)
    else 0

noncomputable def numericReachedInventoryConvolution (pools selected remainder : NumericCycleProfile)
    (inventory : Nat → Nat) : Int :=
  numericInventorySum selected (fun leftInventory => numericInventorySum remainder (fun rightInventory =>
    (numericEquivariantReachableTable pools selected leftInventory : Int) *
      (numericEquivariantAcyclicTable remainder rightInventory : Int) *
      numericReachedInventoryCoefficient selected remainder inventory leftInventory rightInventory))

theorem invariant_selection_full_iff_zero_remainder (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    selected = allInvariantPredicate permutation ↔
      numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) = 0 := by
  have weight : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) =
      (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length :=
    actual_permutation_numeric_profile_weight _ _
  rw [weight]
  constructor
  · intro full
    subst selected
    have none := finite_listing_empty
      (subtypeListing vertices (fun v => ¬ (allInvariantPredicate permutation).val v))
      (fun v => v.property trivial)
    exact congrArg List.length none
  · intro zero
    have none := List.length_eq_zero_iff.mp zero
    apply Subtype.ext
    funext vertex
    apply propext
    constructor
    · intro _
      trivial
    · intro _
      by_cases member : selected.val vertex
      · exact member
      · have impossible := (subtypeListing vertices (fun v => ¬ selected.val v)).complete ⟨vertex, member⟩
        rw [none] at impossible
        cases impossible

theorem equivariant_reached_coefficient_numeric (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventoryReachedCoefficient vertices permutation selected inventory leftInventory rightInventory =
      numericReachedInventoryCoefficient (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory leftInventory rightInventory := by
  unfold equivariantInventoryReachedCoefficient numericReachedInventoryCoefficient
  by_cases full : selected = allInvariantPredicate permutation
  · rw [if_pos full, if_pos ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mp full)]
  · have notzero : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) ≠ 0 :=
      fun zero => full ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mpr zero)
    rw [if_neg full, if_neg notzero]
    unfold actualMarkedNumericProfile actualUnmarkedNumericProfile complementInvariantPredicate
    simp only [actual_permutation_numeric_profile_weight, actual_permutation_numeric_profile_inventory]

/-- The actual proper reached-support term is a numeric A/D convolution.
Full supports are excluded exactly by zero remainder weight. -/
theorem equivariant_reached_inventory_convolution_numeric (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (inventory : Nat → Nat) :
    equivariantReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory =
      numericReachedInventoryConvolution (actualPermutationNumericProfile pools poolPermutation)
        (actualMarkedNumericProfile vertices permutation selected)
        (actualUnmarkedNumericProfile vertices permutation selected) inventory := by
  let leftVertices := subtypeListing vertices selected.val
  let rightVertices := subtypeListing vertices (fun v => ¬ selected.val v)
  let leftPermutation := invariantSubsetPermutation permutation selected
  let rightPermutation := invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)
  let left := actualPermutationNumericProfile leftVertices leftPermutation
  let right := actualPermutationNumericProfile rightVertices rightPermutation
  let poolProfile := actualPermutationNumericProfile pools poolPermutation
  unfold equivariantReachedInventoryConvolution numericReachedInventoryConvolution
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model leftVertices leftPermutation (fun leftInventory =>
      numericInventorySum right (fun rightInventory =>
        (numericEquivariantReachableTable poolProfile left leftInventory : Int) *
          (numericEquivariantAcyclicTable right rightInventory : Int) *
          numericReachedInventoryCoefficient left right inventory leftInventory rightInventory)))
  intro leftInventory _
  refine (congrArg List.sum (List.map_congr_left ?_)).trans
    (actual_numeric_inventory_sum_model rightVertices rightPermutation (fun rightInventory =>
      (numericEquivariantReachableTable poolProfile left leftInventory.val : Int) *
        (numericEquivariantAcyclicTable right rightInventory : Int) *
        numericReachedInventoryCoefficient left right inventory leftInventory.val rightInventory))
  intro rightInventory _
  have leftCount := actual_equivariant_reachable_table_numeric pools poolPermutation leftVertices leftPermutation leftInventory.val
  have rightCount := actual_equivariant_acyclic_table_numeric rightVertices rightPermutation rightInventory.val
  have kernel := equivariant_reached_coefficient_numeric vertices permutation selected inventory
    leftInventory.val rightInventory.val
  exact congr (congrArg Int.mul
    (congr (congrArg Int.mul (congrArg (fun count : Nat => (count : Int)) leftCount))
      (congrArg (fun count : Nat => (count : Int)) rightCount))) kernel

theorem actual_marked_numeric_weight_le (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) :
    numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation selected) ≤ vertices.elements.length := by
  have total := actual_marked_pair_numeric_weight vertices permutation selected
  omega

theorem actual_marked_numeric_weight_lt_of_proper (vertices : FiniteListing V) (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) (proper : selected ≠ allInvariantPredicate permutation) :
    numericCycleProfileWeight (actualMarkedNumericProfile vertices permutation selected) < vertices.elements.length := by
  have notzero : numericCycleProfileWeight (actualUnmarkedNumericProfile vertices permutation selected) ≠ 0 :=
    fun zero => proper ((invariant_selection_full_iff_zero_remainder vertices permutation selected).mpr zero)
  have total := actual_marked_pair_numeric_weight vertices permutation selected
  omega

end ReducibleFlow.Formal


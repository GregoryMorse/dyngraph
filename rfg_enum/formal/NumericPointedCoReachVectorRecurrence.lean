module
public import PointedInvariantSupportSummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe p
variable {V : Type} {P : Type p}

open Classical

theorem fixed_exit_full_numeric_profile (vertices : FiniteListing V) (permutation : LabelIso V V)
    (exit : V) (fixed : permutation.forward exit = exit) :
    PermutationOrbitInventory vertices permutation =
      (numericRootPoolProfile (actualPermutationNumericProfile
        (subtypeListing vertices (fun v => v ≠ exit)) (fixedRootComplementPermutation permutation exit fixed))).multiplicity := by
  funext length
  have split := invariant_selection_cycle_inventory_split vertices permutation
    (fixedSingletonPredicate permutation exit fixed) length
  rw [congrFun (fixed_singleton_orbit_inventory vertices permutation exit fixed) length] at split
  exact split

theorem actual_numeric_pointed_coreach_vector_recurrence (pools : FiniteListing P) (pool : LabelIso P P)
    (poolProfile : NumericCycleProfile) (samePool : PermutationOrbitInventory pools pool = poolProfile.multiplicity)
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) (fixed : permutation.forward exit = exit)
    (unmarked : NumericCycleProfile)
    (same : PermutationOrbitInventory (subtypeListing vertices (fun v => v ≠ exit))
      (fixedRootComplementPermutation permutation exit fixed) = unmarked.multiplicity) (inventory : Nat → Nat) :
    (numericPointedCoReachTable poolProfile unmarked inventory : Int) =
      (numericEquivariantReachableTable poolProfile (numericRootPoolProfile unmarked) inventory : Int) -
      ((numericCycleSelectionVectorListing unmarked).elements.map (fun selected =>
        numericCycleSelectionBinomial unmarked selected *
          numericPointedCoReachedInventoryConvolution poolProfile
            (numericRootPoolProfile (numericCycleSelectedProfile unmarked selected))
            (numericCycleRemainderProfile unmarked selected) inventory)).sum := by
  have whole : PermutationOrbitInventory vertices permutation = (numericRootPoolProfile unmarked).multiplicity :=
    (fixed_exit_full_numeric_profile vertices permutation exit fixed).trans
      (congrArg (fun multiplicity => addOrbitInventories numericFixedRootProfile.multiplicity multiplicity) same)
  have counted := equivariant_coreach_pointed_inventory_convolution pools pool vertices permutation exit fixed inventory
  rw [numeric_pointed_coreach_table_model pools pool poolProfile samePool vertices permutation exit fixed unmarked same inventory,
    numeric_equivariant_reachable_table_model pools pool poolProfile samePool vertices permutation
      (numericRootPoolProfile unmarked) whole inventory] at counted
  have terms :
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        equivariantPointedCoReachedInventoryConvolution pools pool vertices permutation selected exit inventory)).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        if selected.val exit then numericPointedCoReachedInventoryConvolution poolProfile
          (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected) inventory else 0)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    by_cases inside : selected.val exit
    · rw [if_pos inside]
      exact (equivariant_pointed_coreached_inventory_convolution_numeric pools pool vertices permutation selected exit fixed inside inventory).trans
        (numeric_pointed_coreached_inventory_convolution_profile_invariant
          (actualPermutationNumericProfile pools pool) poolProfile
          (actualMarkedNumericProfile vertices permutation selected) (actualMarkedNumericProfile vertices permutation selected)
          (actualUnmarkedNumericProfile vertices permutation selected) (actualUnmarkedNumericProfile vertices permutation selected)
          samePool rfl rfl inventory)
    · rw [if_neg inside]
      exact equivariant_pointed_coreached_inventory_missing_exit pools pool vertices permutation selected exit inside inventory
  have grouped := actual_pointed_support_profile_vector_sum vertices permutation exit fixed unmarked same
    (fun selected remainder => numericPointedCoReachedInventoryConvolution poolProfile selected remainder inventory)
    (fun firstSelected secondSelected firstRemainder secondRemainder sameSelected sameRemainder =>
      numeric_pointed_coreached_inventory_convolution_profile_invariant poolProfile poolProfile
        firstSelected secondSelected firstRemainder secondRemainder rfl sameSelected sameRemainder inventory)
  exact counted.trans (congrArg (fun correction : Int =>
    (numericEquivariantReachableTable poolProfile (numericRootPoolProfile unmarked) inventory : Int) - correction)
    (terms.trans grouped))

/-- The displayed F recurrence, grouped over only the unmarked cycles.
The exit is always included on the F side, and every selected tail also
enlarges the feeding pool on the A side. Full supports contribute zero. -/
theorem numeric_pointed_coreach_arithmetic_vector_recurrence (pools unmarked : NumericCycleProfile)
    (inventory : Nat → Nat) :
    (numericPointedCoReachTable pools unmarked inventory : Int) =
      (numericEquivariantReachableTable pools (numericRootPoolProfile unmarked) inventory : Int) -
      ((numericCycleSelectionVectorListing unmarked).elements.map (fun selected =>
        numericCycleSelectionBinomial unmarked selected *
          numericPointedCoReachedInventoryConvolution pools
            (numericRootPoolProfile (numericCycleSelectedProfile unmarked selected))
            (numericCycleRemainderProfile unmarked selected) inventory)).sum :=
  actual_numeric_pointed_coreach_vector_recurrence (numericCycleProfileVertexListing pools)
    (numericCycleProfilePermutation pools) pools (numeric_cycle_profile_permutation_inventory pools)
    (optionListing (numericCycleProfileVertexListing unmarked))
    (protectedOptionLabels (numericCycleProfilePermutation unmarked)) none rfl unmarked
    ((protected_option_complement_profile (numericCycleProfileVertexListing unmarked)
      (numericCycleProfilePermutation unmarked)).trans (numeric_cycle_profile_permutation_inventory unmarked)) inventory

end ReducibleFlow.Formal


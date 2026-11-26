module
public import EquivariantPointedCoReachQuotient
public import EquivariantCoReachPointedInventoryConvolution
public import NumericPointedCoReachTableValues
public import NumericInventorySummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem equivariant_quotient_coreach_pool_count_sum (pools : FiniteListing P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) (exit : V) :
    finiteCardinality ⟨equivariantQuotientCoReachPoolComponentsListing pools vertices permutation poolPermutation exit⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        EquivariantPartitionRegionNumber vertices partition *
          EquivariantPartitionCoReachPointedCoreNumber pools poolPermutation vertices partition exit)).sum := by
  let headers := fun partition : EquivariantSetPartition permutation =>
    equivariantCoReachPointedPoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition)
      poolPermutation (Quotient.mk partition.val exit)
  have counted := cardinality_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => ⟨productListing (equivariantPartitionRegionFamilyListing vertices partition) (headers partition)⟩)
    ⟨equivariantQuotientCoReachPoolComponentsListing pools vertices permutation poolPermutation exit⟩
  refine counted.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition⟩ ⟨headers partition⟩ _))

theorem equivariant_quotient_coreach_pool_complete_inventory_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) :
    (finiteCardinality ⟨equivariantQuotientCoReachPoolComponentsListing pools vertices permutation poolPermutation exit⟩ : Int) =
      ((equivariantPartitionInventorySupportListing vertices permutation).elements.map (fun inventory =>
        (EquivariantCoReachPointedInventoryNumber pools poolPermutation vertices permutation exit inventory.val : Int))).sum := by
  classical
  let partitions := equivariantSetPartitionListing vertices permutation
  let support := equivariantPartitionInventorySupportListing vertices permutation
  let weight := fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionNumber vertices partition *
      EquivariantPartitionCoReachPointedCoreNumber pools poolPermutation vertices partition exit
  have actual := equivariant_quotient_coreach_pool_count_sum pools vertices permutation poolPermutation exit
  have cast := congrArg (fun count : Nat => (count : Int)) actual
  have converted := (sum_map_nat_cast partitions.elements weight).symm
  have grouped := integer_weight_sum_over_tag_fibers partitions.elements support
    (finiteTagImageTag (PartitionBlockOrbitInventory vertices)) (fun partition => (weight partition : Int))
  refine cast.trans (converted.trans (grouped.trans ?_))
  exact congrArg List.sum (List.map_congr_left (fun inventory _ =>
    equivariant_pointed_coreached_inventory_decorated_tag_fiber pools poolPermutation vertices permutation exit inventory))

theorem equivariant_pointed_coreach_pool_complete_inventory_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) (exit : RootComplement h) :
    (finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing pools vertices permutation h fixed poolPermutation exit⟩ : Int) =
      ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun inventory =>
          (EquivariantCoReachPointedInventoryNumber pools poolPermutation (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed) exit inventory.val : Int))).sum :=
  (congrArg (fun count : Nat => (count : Int))
    (equivariant_pointed_coreach_pool_quotient_count pools vertices permutation fixed poolPermutation exit)).trans
      (equivariant_quotient_coreach_pool_complete_inventory_sum pools poolPermutation
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed) exit)

theorem equivariant_pointed_coreach_pool_numeric_inventory_sum {X Y : Type} (pools : FiniteListing Y)
    (poolPermutation : LabelIso Y Y) (vertices : FiniteListing X) (permutation : LabelIso X X)
    {h : X} (fixed : permutation.forward h = h) (exit : RootComplement h)
    (fixedExit : permutation.forward exit.val = exit.val) :
    (finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing pools vertices permutation h fixed poolPermutation exit⟩ : Int) =
      numericInventorySum
        (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed))
        (fun inventory => (numericPointedCoReachTable (actualPermutationNumericProfile pools poolPermutation)
          (numericCycleProfileRemoveUnit (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed))) inventory : Int)) := by
  let complement := subtypeListing vertices (fun v => v ≠ h)
  let restricted := fixedRootComplementPermutation permutation h fixed
  have actual := equivariant_pointed_coreach_pool_complete_inventory_sum pools poolPermutation vertices permutation fixed exit
  have numbers : EquivariantCoReachPointedInventoryNumber pools poolPermutation complement restricted exit =
      numericPointedCoReachTable (actualPermutationNumericProfile pools poolPermutation)
        (numericCycleProfileRemoveUnit (actualPermutationNumericProfile complement restricted)) :=
    funext (fun inventory => actual_pointed_coreach_table_numeric pools poolPermutation complement restricted exit
      (Subtype.ext fixedExit) inventory)
  change (finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing pools vertices permutation h fixed poolPermutation exit⟩ : Int) =
    ((equivariantPartitionInventorySupportListing complement restricted).elements.map
      (fun inventory => (EquivariantCoReachPointedInventoryNumber pools poolPermutation complement restricted exit inventory.val : Int))).sum at actual
  rw [numbers] at actual
  exact actual.trans (actual_numeric_inventory_sum_model complement restricted
    (fun inventory => (numericPointedCoReachTable (actualPermutationNumericProfile pools poolPermutation)
      (numericCycleProfileRemoveUnit (actualPermutationNumericProfile complement restricted)) inventory : Int)))

end ReducibleFlow.Formal


module
public import EquivariantPointedPoolQuotient
public import EquivariantFixedHeaderInventoryFormula
public import NumericInventorySummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem equivariant_quotient_pool_count_sum (pools : FiniteListing P) (vertices : FiniteListing V)
    (permutation : LabelIso V V) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantQuotientPoolComponentsListing pools vertices permutation poolPermutation⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        EquivariantPartitionRegionNumber vertices partition *
          EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition)).sum := by
  let headers := fun partition : EquivariantSetPartition permutation =>
    equivariantReachablePoolHeaderGraphListing pools vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) poolPermutation
  have counted := cardinality_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => ⟨productListing (equivariantPartitionRegionFamilyListing vertices partition) (headers partition)⟩)
    ⟨equivariantQuotientPoolComponentsListing pools vertices permutation poolPermutation⟩
  refine counted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition⟩ ⟨headers partition⟩ _

theorem equivariant_quotient_pool_complete_inventory_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V) :
    (finiteCardinality ⟨equivariantQuotientPoolComponentsListing pools vertices permutation poolPermutation⟩ : Int) =
      ((equivariantPartitionInventorySupportListing vertices permutation).elements.map (fun inventory =>
        (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory.val : Int))).sum := by
  classical
  let partitions := equivariantSetPartitionListing vertices permutation
  let support := equivariantPartitionInventorySupportListing vertices permutation
  let weight := fun partition : EquivariantSetPartition permutation =>
    EquivariantPartitionRegionNumber vertices partition *
      EquivariantPartitionReachableCoreNumber pools poolPermutation vertices partition
  have actual := equivariant_quotient_pool_count_sum pools vertices permutation poolPermutation
  have cast := congrArg (fun count : Nat => (count : Int)) actual
  have converted := (sum_map_nat_cast partitions.elements weight).symm
  have grouped := integer_weight_sum_over_tag_fibers partitions.elements support
    (finiteTagImageTag (PartitionBlockOrbitInventory vertices)) (fun partition => (weight partition : Int))
  refine cast.trans (converted.trans (grouped.trans ?_))
  exact congrArg List.sum (List.map_congr_left (fun inventory _ =>
    equivariant_reachable_inventory_tag_fiber pools poolPermutation vertices permutation inventory))

theorem equivariant_pointed_pool_complete_inventory_sum (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) :
    (finiteCardinality ⟨equivariantPointedPoolComponentsListing pools vertices permutation h fixed poolPermutation⟩ : Int) =
      ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun inventory =>
          (EquivariantReachableInventoryNumber pools poolPermutation (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed) inventory.val : Int))).sum :=
  (congrArg (fun count : Nat => (count : Int))
    (equivariant_pointed_pool_quotient_count pools vertices permutation fixed poolPermutation)).trans
      (equivariant_quotient_pool_complete_inventory_sum pools poolPermutation
        (subtypeListing vertices (fun v => v ≠ h)) (fixedRootComplementPermutation permutation h fixed))

theorem equivariant_pointed_pool_numeric_inventory_sum {X Y : Type} (pools : FiniteListing Y)
    (poolPermutation : LabelIso Y Y) (vertices : FiniteListing X) (permutation : LabelIso X X)
    {h : X} (fixed : permutation.forward h = h) :
    (finiteCardinality ⟨equivariantPointedPoolComponentsListing pools vertices permutation h fixed poolPermutation⟩ : Int) =
      numericInventorySum
        (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
          (fixedRootComplementPermutation permutation h fixed))
        (fun inventory => (numericEquivariantReachableTable (actualPermutationNumericProfile pools poolPermutation)
          (actualPermutationNumericProfile (subtypeListing vertices (fun v => v ≠ h))
            (fixedRootComplementPermutation permutation h fixed)) inventory : Int)) := by
  let complement := subtypeListing vertices (fun v => v ≠ h)
  let restricted := fixedRootComplementPermutation permutation h fixed
  have actual := equivariant_pointed_pool_complete_inventory_sum pools poolPermutation vertices permutation fixed
  have numbers : EquivariantReachableInventoryNumber pools poolPermutation complement restricted =
      numericEquivariantReachableTable (actualPermutationNumericProfile pools poolPermutation)
        (actualPermutationNumericProfile complement restricted) :=
    funext (fun inventory => actual_equivariant_reachable_table_numeric pools poolPermutation complement restricted inventory)
  change (finiteCardinality ⟨equivariantPointedPoolComponentsListing pools vertices permutation h fixed poolPermutation⟩ : Int) =
    ((equivariantPartitionInventorySupportListing complement restricted).elements.map
      (fun inventory => (EquivariantReachableInventoryNumber pools poolPermutation complement restricted inventory.val : Int))).sum at actual
  rw [numbers] at actual
  exact actual.trans (actual_numeric_inventory_sum_model complement restricted
    (fun inventory => (numericEquivariantReachableTable (actualPermutationNumericProfile pools poolPermutation)
      (actualPermutationNumericProfile complement restricted) inventory : Int)))

end ReducibleFlow.Formal


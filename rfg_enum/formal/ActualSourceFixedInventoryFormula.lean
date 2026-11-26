module
public import GraphInvariantInventoryClasses
public import EquivariantSourcePoolQuotientReindexing
public import EquivariantFixedHeaderInventoryFormula
public import NumericInventorySummation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sourceInvariantCoreLabels (root : V) (permutation : LabelIso V V) :
    LabelIso {graph : {edges // Loopless edges ∧ RootedSource root edges} //
      PermutationInvariant permutation graph.val} (EquivariantRootSourceCore permutation root) where
  forward graph := ⟨⟨graph.val.val, graph.val.property.2.1.1, graph.val.property.1,
    graph.val.property.2.2, graph.val.property.2.1.2⟩, graph.property⟩
  backward core := ⟨⟨core.val.val, core.val.property.2.1,
    ⟨core.val.property.1, core.val.property.2.2.2⟩, core.val.property.2.2.1⟩, core.property⟩
  left_inverse _ := Subtype.ext (Subtype.ext rfl)
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem actual_source_invariant_core_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
      permutation).elements.length = finiteCardinality ⟨equivariantRootSourceCoreListing vertices permutation root⟩ := by
  let labels := sourceInvariantCoreLabels root permutation
  exact (bijection_listing_length
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges) permutation)
    (equivariantRootSourceCoreListing vertices permutation root)
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_from_listing ⟨equivariantRootSourceCoreListing vertices permutation root⟩
        (equivariantRootSourceCoreListing vertices permutation root)).symm

theorem equivariant_quotient_source_pool_count_sum (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨equivariantQuotientSourcePoolComponentsListing vertices permutation⟩ =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        EquivariantPartitionRegionNumber vertices partition *
          EquivariantPartitionReachableCoreNumber unitListing sourceRootPoolPermutation vertices partition)).sum := by
  let headers := fun partition : EquivariantSetPartition permutation =>
    equivariantReachablePoolHeaderGraphListing unitListing vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) sourceRootPoolPermutation
  have counted := cardinality_sigma (equivariantSetPartitionListing vertices permutation)
    (fun partition => ⟨productListing (equivariantPartitionRegionFamilyListing vertices partition) (headers partition)⟩)
    ⟨equivariantQuotientSourcePoolComponentsListing vertices permutation⟩
  refine counted.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  exact cardinality_product ⟨equivariantPartitionRegionFamilyListing vertices partition⟩ ⟨headers partition⟩ _

theorem equivariant_root_source_inventory_formula (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    (finiteCardinality ⟨equivariantRootSourceCoreListing vertices permutation root⟩ : Int) =
      ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun vertex => vertex ≠ root))
        (fixedRootComplementPermutation permutation root fixed)).elements.map (fun inventory =>
          (EquivariantReachableInventoryNumber unitListing sourceRootPoolPermutation
            (subtypeListing vertices (fun vertex => vertex ≠ root))
            (fixedRootComplementPermutation permutation root fixed) inventory.val : Int))).sum := by
  classical
  let complement := subtypeListing vertices (fun vertex => vertex ≠ root)
  let restricted := fixedRootComplementPermutation permutation root fixed
  let partitions := equivariantSetPartitionListing complement restricted
  let support := equivariantPartitionInventorySupportListing complement restricted
  let weight := fun partition : EquivariantSetPartition restricted =>
    EquivariantPartitionRegionNumber complement partition *
      EquivariantPartitionReachableCoreNumber unitListing sourceRootPoolPermutation complement partition
  have actual := (equivariant_root_source_quotient_count vertices permutation fixed).trans
    (equivariant_quotient_source_pool_count_sum complement restricted)
  have cast := congrArg (fun count : Nat => (count : Int)) actual
  have converted := (sum_map_nat_cast partitions.elements weight).symm
  have grouped := integer_weight_sum_over_tag_fibers partitions.elements support
    (finiteTagImageTag (PartitionBlockOrbitInventory complement)) (fun partition => (weight partition : Int))
  refine cast.trans (converted.trans (grouped.trans ?_))
  exact congrArg List.sum (List.map_congr_left (fun inventory _ =>
    equivariant_reachable_inventory_tag_fiber unitListing sourceRootPoolPermutation complement restricted inventory))

theorem actual_source_inventory_fixed_count (vertices : FiniteListing V) (root : V)
    (permutation : LabelIso V V) (fixed : permutation.forward root = root) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
      permutation).elements.length : Int) =
      ((equivariantPartitionInventorySupportListing (subtypeListing vertices (fun vertex => vertex ≠ root))
        (fixedRootComplementPermutation permutation root fixed)).elements.map (fun inventory =>
          (EquivariantReachableInventoryNumber unitListing sourceRootPoolPermutation
            (subtypeListing vertices (fun vertex => vertex ≠ root))
            (fixedRootComplementPermutation permutation root fixed) inventory.val : Int))).sum :=
  (congrArg (fun count : Nat => (count : Int))
    (actual_source_invariant_core_count vertices root permutation)).trans
      (equivariant_root_source_inventory_formula vertices root permutation fixed)

theorem actual_source_numeric_fixed_count {X : Type} (vertices : FiniteListing X) (root : X)
    (permutation : LabelIso X X) (fixed : permutation.forward root = root) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
      permutation).elements.length : Int) =
      numericInventorySum
        (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
          (fixedRootComplementPermutation permutation root fixed))
        (fun inventory => (numericEquivariantReachableTable
          (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
          (actualPermutationNumericProfile (subtypeListing vertices (fun vertex => vertex ≠ root))
            (fixedRootComplementPermutation permutation root fixed)) inventory : Int)) := by
  let complement := subtypeListing vertices (fun vertex => vertex ≠ root)
  let restricted := fixedRootComplementPermutation permutation root fixed
  have actual := actual_source_inventory_fixed_count vertices root permutation fixed
  have numbers : EquivariantReachableInventoryNumber unitListing sourceRootPoolPermutation complement restricted =
      numericEquivariantReachableTable (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
        (actualPermutationNumericProfile complement restricted) :=
    funext (fun inventory => actual_equivariant_reachable_table_numeric unitListing sourceRootPoolPermutation
      complement restricted inventory)
  change ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedSource root edges)
      permutation).elements.length : Int) =
    ((equivariantPartitionInventorySupportListing complement restricted).elements.map
      (fun inventory => (EquivariantReachableInventoryNumber unitListing sourceRootPoolPermutation
        complement restricted inventory.val : Int))).sum at actual
  rw [numbers] at actual
  exact actual.trans (actual_numeric_inventory_sum_model complement restricted
    (fun inventory => (numericEquivariantReachableTable
      (actualPermutationNumericProfile unitListing sourceRootPoolPermutation)
      (actualPermutationNumericProfile complement restricted) inventory : Int)))

end ReducibleFlow.Formal


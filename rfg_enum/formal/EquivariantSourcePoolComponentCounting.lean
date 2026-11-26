module
public import EquivariantSourcePoolComponentFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem equivariant_source_pool_component_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantSourcePoolComponentsListing vertices permutation h fixed⟩ =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          finiteCardinality ⟨equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition⟩)).sum := by
  have counted := cardinality_sigma (equivariantPointedPartitionListing vertices permutation h)
    (fun partition => ⟨productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition)⟩)
    ⟨equivariantSourcePoolComponentsListing vertices permutation h fixed⟩
  exact counted.trans (congrArg List.sum (List.map_congr_left (fun partition _ =>
    cardinality_product ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩
      ⟨equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition⟩ _)))

theorem equivariant_root_source_component_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantRootSourceCoreListing vertices permutation h⟩ =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          finiteCardinality ⟨equivariantPointedPartitionPoolGraphListing vertices permutation fixed partition⟩)).sum :=
  (equivariant_root_source_component_count vertices permutation h fixed).trans
    (equivariant_source_pool_component_partition_sum vertices permutation h fixed)

theorem equivariant_root_region_component_return_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantSourcePoolComponentsListing vertices permutation h fixed).elements.map (fun data =>
        finiteCardinality ⟨equivariantRootReturnBitsListing vertices permutation h fixed
          ((equivariantRootSourceComponentLabels vertices permutation h fixed).backward data)⟩)).sum :=
  (equivariant_root_region_core_return_sum vertices permutation h fixed).trans
    (equivariant_root_source_component_weighted_sum vertices permutation h fixed
      (fun core => finiteCardinality ⟨equivariantRootReturnBitsListing vertices permutation h fixed core⟩))

theorem actual_fixed_header_region_component_return_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ActualFixedHeaderRegionNumber vertices permutation =
      ((equivariantSourcePoolComponentsListing (optionListing vertices) (protectedOptionLabels permutation) none rfl).elements.map
        (fun data => finiteCardinality ⟨equivariantRootReturnBitsListing (optionListing vertices)
          (protectedOptionLabels permutation) none rfl
          ((equivariantRootSourceComponentLabels (optionListing vertices) (protectedOptionLabels permutation) none rfl).backward data)⟩)).sum :=
  equivariant_root_region_component_return_sum (optionListing vertices) (protectedOptionLabels permutation) none rfl

end ReducibleFlow.Formal


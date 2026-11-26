module
public import EquivariantQuotientSinkReturns
public import EquivariantTaggedReturnSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev EquivariantQuotientReturnPopulation (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  EquivariantPartitionRegionFamily vertices partition × EquivariantQuotientSourcePoolGraph partition

noncomputable def equivariantQuotientReturnPopulationListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (EquivariantQuotientReturnPopulation vertices partition) :=
  productListing (equivariantPartitionRegionFamilyListing vertices partition)
    (equivariantReachablePoolHeaderGraphListing unitListing vertices (quotientListing vertices partition.val)
      (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) sourceRootPoolPermutation)

abbrev EquivariantQuotientReturnAssembly (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  EquivariantTaggedReturnAssembly permutation (equivariantPartitionBlockPermutation partition)
    (Quotient.mk partition.val)
    (fun data : EquivariantQuotientReturnPopulation vertices partition =>
      equivariantQuotientSinkPredicate partition data.snd)

noncomputable def equivariantQuotientReturnAssemblyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    FiniteListing (EquivariantQuotientReturnAssembly vertices partition) :=
  equivariantTaggedReturnAssemblyListing vertices (equivariantQuotientReturnPopulationListing vertices partition)
    permutation (equivariantPartitionBlockPermutation partition) (Quotient.mk partition.val)
    (fun data => equivariantQuotientSinkPredicate partition data.snd)

theorem equivariant_quotient_return_assembly_count (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    finiteCardinality ⟨equivariantQuotientReturnAssemblyListing vertices partition⟩ =
      ((equivariantQuotientReturnPopulationListing vertices partition).elements.map (fun data =>
        finiteCardinality ⟨equivariantQuotientSinkReturnBitsListing vertices partition data.snd⟩)).sum :=
  cardinality_sigma (equivariantQuotientReturnPopulationListing vertices partition)
    (fun data => ⟨equivariantQuotientSinkReturnBitsListing vertices partition data.snd⟩) _

/-- The transported pointed return weight is the direct quotient-header
weight, not a count attached to an opaque inverse transport. -/
theorem equivariant_root_region_direct_quotient_return_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantQuotientSourcePoolComponentsListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun data =>
          finiteCardinality ⟨equivariantQuotientSinkReturnBitsListing
            (subtypeListing vertices (fun v => v ≠ h)) data.fst data.snd.snd⟩)).sum := by
  apply (equivariant_root_region_partition_return_sum vertices permutation h fixed).trans
  exact weighted_sum_relabel (equivariantSourcePoolComponentsListing vertices permutation h fixed)
    (equivariantQuotientSourcePoolComponentsListing (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed))
    (equivariantSourcePoolQuotientLabels vertices permutation fixed)
    (fun data => finiteCardinality ⟨equivariantPartitionSinkReturnBitsListing vertices permutation fixed
      data.fst data.snd.snd⟩)
    (fun data => finiteCardinality ⟨equivariantQuotientSinkReturnBitsListing
      (subtypeListing vertices (fun v => v ≠ h)) data.fst data.snd.snd⟩)
    (fun data => equivariant_pointed_quotient_return_count vertices permutation fixed data.fst data.snd.snd)

theorem equivariant_root_region_quotient_assembly_sum {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ =
      ((equivariantSetPartitionListing (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed)).elements.map (fun partition =>
          finiteCardinality ⟨equivariantQuotientReturnAssemblyListing
            (subtypeListing vertices (fun v => v ≠ h)) partition⟩)).sum := by
  apply (equivariant_root_region_direct_quotient_return_sum vertices permutation fixed).trans
  have grouped := weighted_sigma_sum
    (equivariantSetPartitionListing (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed))
    (fun partition => equivariantQuotientReturnPopulationListing (subtypeListing vertices (fun v => v ≠ h)) partition)
    (fun data => finiteCardinality ⟨equivariantQuotientSinkReturnBitsListing
      (subtypeListing vertices (fun v => v ≠ h)) data.fst data.snd.snd⟩)
  apply grouped.trans
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    (equivariant_quotient_return_assembly_count (subtypeListing vertices (fun v => v ≠ h)) partition).symm))

theorem actual_fixed_header_quotient_assembly_sum (vertices : FiniteListing V) (permutation : LabelIso V V) :
    ActualFixedHeaderRegionNumber vertices permutation =
      ((equivariantSetPartitionListing (subtypeListing (optionListing vertices) (fun v => v ≠ none))
        (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl)).elements.map (fun partition =>
          finiteCardinality ⟨equivariantQuotientReturnAssemblyListing
            (subtypeListing (optionListing vertices) (fun v => v ≠ none)) partition⟩)).sum :=
  equivariant_root_region_quotient_assembly_sum (optionListing vertices) (protectedOptionLabels permutation) rfl

end ReducibleFlow.Formal


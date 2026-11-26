module
public import SesePhiOuterCounting
public import SeseIndependentProductCounts

@[expose] public section

/-! Whole original fixed-header block count, transferred through the
complete block/Phi bijection to every partition and independent factor. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def seseBlockPhiCellListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : FiniteListing (SeseBlockPhiCellData partition) :=
  productListing (seseFlatReturnPairListing (sesePartitionAtomListing vertices partition)
    (sesePartitionRoot partition)) (seseIndependentBlocksListing vertices partition)

noncomputable def seseBlockPhiAssemblyListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SeseBlockPhiAssembly V h) :=
  sigmaListing (pointedPartitionListing vertices h) (seseBlockPhiCellListing vertices)

theorem sese_block_phi_original_family_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ =
      finiteCardinality ⟨seseBlockPhiAssemblyListing vertices h⟩ :=
  cardinality_bijection _ _ (extractSeseBlockPhiAssembly vertices)
    (compileSeseBlockPhiAssembly vertices) (sese_block_phi_compile_extract vertices)
    (sese_block_phi_extract_compile vertices)

theorem sese_block_phi_original_partition_sum (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        finiteCardinality ⟨seseBlockPhiCellListing vertices partition⟩)).sum :=
  (sese_block_phi_original_family_count vertices h).trans
    (cardinality_sigma (pointedPartitionListing vertices h)
      (fun partition => ⟨seseBlockPhiCellListing vertices partition⟩)
      ⟨seseBlockPhiAssemblyListing vertices h⟩)

theorem sese_block_phi_cell_product_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    finiteCardinality ⟨seseBlockPhiCellListing vertices partition⟩ =
      finiteCardinality ⟨seseFlatReturnPairListing (sesePartitionAtomListing vertices partition)
        (sesePartitionRoot partition)⟩ *
      ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
        finiteCardinality ⟨seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
          (sesePartitionBlockHeader partition q.val)⟩)).prod := by
  have counted := cardinality_product
    ⟨seseFlatReturnPairListing (sesePartitionAtomListing vertices partition) (sesePartitionRoot partition)⟩
    ⟨seseIndependentBlocksListing vertices partition⟩ ⟨seseBlockPhiCellListing vertices partition⟩
  rw [sese_independent_blocks_count] at counted
  exact counted

noncomputable def sesePartitionPhiWeight (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : Nat :=
  ReturnLeafNumber ((sesePartitionAtomListing vertices partition).elements.length - 1) *
    ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
      SeseFixedHeaderNumber (sesePartitionFiberListing vertices partition q.val).elements.length)).prod

theorem sese_block_phi_cell_numeric_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    finiteCardinality ⟨seseBlockPhiCellListing vertices partition⟩ =
      sesePartitionPhiWeight vertices partition := by
  rw [sese_block_phi_cell_product_count, sese_flat_return_pair_count_by_size]
  apply congrArg (fun value => ReturnLeafNumber
    ((sesePartitionAtomListing vertices partition).elements.length - 1) * value)
  apply congrArg List.prod
  exact List.map_congr_left (fun q _ => sese_fixed_header_count_by_size
    (sesePartitionFiberListing vertices partition q.val) (sesePartitionBlockHeader partition q.val))

theorem sese_block_phi_original_partition_product_sum (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseFixedHeaderBlockListing vertices h⟩ =
      ((pointedPartitionListing vertices h).elements.map (sesePartitionPhiWeight vertices)).sum := by
  rw [sese_block_phi_original_partition_sum]
  apply congrArg List.sum
  exact List.map_congr_left (fun partition _ => sese_block_phi_cell_numeric_count vertices partition)

end ReducibleFlow.Formal


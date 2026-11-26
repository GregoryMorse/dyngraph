module
public import SeseFixedHeaderBlockCounting
public import FinitePiBoundary

@[expose] public section

/-! Whole fixed-partition cardinality and the original graph's complete
partition-product sum. Listings establish finiteness of the actual factors;
they do not replace the remaining composition-series evaluator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def seseProperPartitionAtomListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : FiniteListing (SeseProperPartitionAtom partition) :=
  subtypeListing (sesePartitionAtomListing vertices partition)
    (fun q => q ≠ sesePartitionLabel partition h)

noncomputable def sesePartitionFiberListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) (q : SesePartitionAtom partition) :
    FiniteListing (SesePartitionFiber partition q) :=
  subtypeListing vertices (fun x => sesePartitionLabel partition x = q)

noncomputable def seseIndependentBlocksListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : FiniteListing (SeseIndependentBlocks partition) :=
  generalPiListing (seseProperPartitionAtomListing vertices partition)
    (fun q => seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
      (sesePartitionBlockHeader partition q.val))

noncomputable def seseIndependentCellFactorsListing (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : FiniteListing (SeseIndependentCellFactors partition) :=
  productListing (validFlatGraphListing (sesePartitionAtomListing vertices partition) (sesePartitionRoot partition))
    (seseIndependentBlocksListing vertices partition)

theorem sese_independent_blocks_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    finiteCardinality ⟨seseIndependentBlocksListing vertices partition⟩ =
      ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
        finiteCardinality ⟨seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
          (sesePartitionBlockHeader partition q.val)⟩)).prod :=
  cardinality_pi_general (seseProperPartitionAtomListing vertices partition)
    (fun q => ⟨seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
      (sesePartitionBlockHeader partition q.val)⟩) ⟨seseIndependentBlocksListing vertices partition⟩

theorem sese_normalized_cell_product_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    finiteCardinality ⟨seseNormalizedCellListing vertices partition⟩ =
      finiteCardinality ⟨validFlatGraphListing (sesePartitionAtomListing vertices partition)
        (sesePartitionRoot partition)⟩ *
      ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
        finiteCardinality ⟨seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
          (sesePartitionBlockHeader partition q.val)⟩)).prod := by
  have factorCount := cardinality_product
      ⟨validFlatGraphListing (sesePartitionAtomListing vertices partition) (sesePartitionRoot partition)⟩
      ⟨seseIndependentBlocksListing vertices partition⟩
      ⟨seseIndependentCellFactorsListing vertices partition⟩
  rw [sese_independent_blocks_count] at factorCount
  exact (cardinality_bijection _ ⟨seseIndependentCellFactorsListing vertices partition⟩
    splitSeseIndependentCells joinSeseIndependentCells sese_independent_join_split
      sese_independent_split_join).trans factorCount

noncomputable def sesePartitionProductWeight (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) : Nat :=
  FlatNumber ((sesePartitionAtomListing vertices partition).elements.length - 1) *
    ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
      SeseFixedHeaderNumber (sesePartitionFiberListing vertices partition q.val).elements.length)).prod

theorem sese_normalized_cell_numeric_product_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    finiteCardinality ⟨seseNormalizedCellListing vertices partition⟩ =
      sesePartitionProductWeight vertices partition := by
  rw [sese_normalized_cell_product_count, flat_graph_count_by_size]
  apply congrArg (fun value => FlatNumber ((sesePartitionAtomListing vertices partition).elements.length - 1) * value)
  apply congrArg List.prod
  exact List.map_congr_left (fun q _ => sese_fixed_header_count_by_size
    (sesePartitionFiberListing vertices partition q.val) (sesePartitionBlockHeader partition q.val))

theorem sese_normalized_original_partition_product_sum (vertices : FiniteListing V) (h : V) :
    RootSubsetNumber vertices (fun _ => True) =
      ((pointedPartitionListing vertices h).elements.map (sesePartitionProductWeight vertices)).sum := by
  rw [sese_normalized_original_partition_sum vertices h]
  apply congrArg List.sum
  exact List.map_congr_left (fun partition _ => sese_normalized_cell_numeric_product_count vertices partition)

theorem sese_numeric_original_partition_product_sum (n : Nat) :
    EverywhereStrongNumber (n + 1) =
      ((pointedPartitionListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).elements.map
        (sesePartitionProductWeight (finListing (n + 1)))).sum :=
  sese_normalized_original_partition_product_sum (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

theorem sese_proper_fiber_header_factor (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) (q : SeseProperPartitionAtom partition) :
    SeseBlockNumber (sesePartitionFiberListing vertices partition q.val).elements.length =
      (sesePartitionFiberListing vertices partition q.val).elements.length *
        finiteCardinality ⟨seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
          (sesePartitionBlockHeader partition q.val)⟩ := by
  rw [sese_block_number_header_factor, sese_fixed_header_count_by_size]

theorem sese_proper_fiber_header_quotient (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) (q : SeseProperPartitionAtom partition) :
    SeseBlockNumber (sesePartitionFiberListing vertices partition q.val).elements.length /
      (sesePartitionFiberListing vertices partition q.val).elements.length =
        finiteCardinality ⟨seseFixedHeaderBlockListing (sesePartitionFiberListing vertices partition q.val)
          (sesePartitionBlockHeader partition q.val)⟩ := by
  rw [sese_block_number_fixed_header_quotient _ (finite_listing_positive
    (sesePartitionFiberListing vertices partition q.val) (sesePartitionBlockHeader partition q.val)),
    sese_fixed_header_count_by_size]

theorem sese_partition_product_block_quotients (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    sesePartitionProductWeight vertices partition =
      FlatNumber ((sesePartitionAtomListing vertices partition).elements.length - 1) *
        ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
          SeseBlockNumber (sesePartitionFiberListing vertices partition q.val).elements.length /
            (sesePartitionFiberListing vertices partition q.val).elements.length)).prod := by
  apply congrArg (fun value => FlatNumber ((sesePartitionAtomListing vertices partition).elements.length - 1) * value)
  apply congrArg List.prod
  exact List.map_congr_left (fun q _ => (sese_block_number_fixed_header_quotient _
    (finite_listing_positive (sesePartitionFiberListing vertices partition q.val)
      (sesePartitionBlockHeader partition q.val))).symm)

theorem sese_original_block_quotient_partition_sum (vertices : FiniteListing V) (h : V) :
    RootSubsetNumber vertices (fun _ => True) =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        FlatNumber ((sesePartitionAtomListing vertices partition).elements.length - 1) *
          ((seseProperPartitionAtomListing vertices partition).elements.map (fun q =>
            SeseBlockNumber (sesePartitionFiberListing vertices partition q.val).elements.length /
              (sesePartitionFiberListing vertices partition q.val).elements.length)).prod)).sum := by
  rw [sese_normalized_original_partition_product_sum vertices h]
  apply congrArg List.sum
  exact List.map_congr_left (fun partition _ => sese_partition_product_block_quotients vertices partition)

end ReducibleFlow.Formal


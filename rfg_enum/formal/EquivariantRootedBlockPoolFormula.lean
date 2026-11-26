module
public import EquivariantRootedBlockPartitions
public import EquivariantRootedOutsidePoolTransport
public import EquivariantGeneralPoolInventoryFormula
public import WeightedRowCapacities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem equivariant_pointed_pool_partition_sum (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantPointedPoolComponentsListing pools vertices permutation h fixed poolPermutation⟩ =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          finiteCardinality ⟨equivariantPointedPartitionGeneralPoolGraphListing pools vertices permutation fixed
            partition poolPermutation⟩)).sum := by
  have counted := cardinality_sigma (equivariantPointedPartitionListing vertices permutation h)
    (fun partition => ⟨productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantPointedPartitionGeneralPoolGraphListing pools vertices permutation fixed partition poolPermutation)⟩)
    ⟨equivariantPointedPoolComponentsListing pools vertices permutation h fixed poolPermutation⟩
  refine counted.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    cardinality_product ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩
      ⟨equivariantPointedPartitionGeneralPoolGraphListing pools vertices permutation fixed partition poolPermutation⟩ _))

noncomputable def rootedBlockRegionNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (block : EquivariantRootedBlock permutation h) : Nat :=
  finiteCardinality ⟨equivariantStrongRootedGraphListing (subtypeListing vertices block.val.val)
    (rootedBlockPoolPermutation permutation block) ⟨h, block.val.property⟩⟩

noncomputable def rootedBlockOutsidePoolNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (block : EquivariantRootedBlock permutation h) : Nat :=
  finiteCardinality ⟨equivariantPointedPoolComponentsListing (subtypeListing vertices block.val.val)
    (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
    (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none rfl
    (rootedBlockPoolPermutation permutation block)⟩

noncomputable def rootedBlockPartitionFiberWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (block : EquivariantRootedBlock permutation h)
    (partition : EquivariantPointedPartition
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none) : Nat :=
  finiteCardinality ⟨equivariantPointedPartitionRegionsListing
    (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
    (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) rfl partition⟩ *
      finiteCardinality ⟨equivariantPointedPartitionGeneralPoolGraphListing (subtypeListing vertices block.val.val)
        (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
        (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) rfl partition
        (rootedBlockPoolPermutation permutation block)⟩

theorem equivariant_rooted_block_partition_factor_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h)
    (data : EquivariantRootedBlockPartitions permutation h) :
    equivariantRootedSplitFactorWeight vertices permutation fixed
      (equivariantRootedBlockPartitionsToSplit permutation data) =
        rootedBlockRegionNumber vertices permutation data.fst *
          rootedBlockPartitionFiberWeight vertices permutation data.fst data.snd := by
  let split := equivariantRootedBlockPartitionsToSplit permutation data
  let invariant := equivariantRootedSplitBlockInvariant permutation split
  let outside := equivariant_rooted_split_outside_covariance permutation split
  dsimp only [equivariantRootedSplitFactorWeight]
  rw [equivariant_rooted_other_region_count vertices permutation fixed split.val invariant outside,
    equivariant_rooted_outside_pool_count vertices permutation split.val invariant outside]
  exact Nat.mul_assoc _ _ _

theorem rooted_block_outside_pool_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (block : EquivariantRootedBlock permutation h) :
    rootedBlockOutsidePoolNumber vertices permutation block =
      ((equivariantPointedPartitionListing
        (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
        (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none).elements.map
          (rootedBlockPartitionFiberWeight vertices permutation block)).sum :=
  equivariant_pointed_pool_partition_sum (subtypeListing vertices block.val.val)
    (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
    (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) rfl
    (rootedBlockPoolPermutation permutation block)

/-- The complete fixed-root count, split over invariant blocks containing
the fixed root. Every root-block vertex is retained in the reachable pool. -/
theorem actual_rooted_fixed_block_pool_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) :
    (rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedReducible h edges) permutation).elements.length =
      ((equivariantRootedBlockListing vertices permutation h).elements.map (fun block =>
        rootedBlockRegionNumber vertices permutation block *
          rootedBlockOutsidePoolNumber vertices permutation block)).sum := by
  rw [actual_rooted_fixed_root_block_pool_sum vertices permutation h fixed,
    equivariant_rooted_block_partition_weighted_sum vertices permutation h]
  change ((sigmaListing (equivariantRootedBlockListing vertices permutation h)
    (fun block => equivariantPointedPartitionListing
      (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none)).elements.map
        (fun data => equivariantRootedSplitFactorWeight vertices permutation fixed
          (equivariantRootedBlockPartitionsToSplit permutation data))).sum = _
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  let partitions := equivariantPointedPartitionListing
    (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
    (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none
  have weights : (partitions.elements.map (fun partition =>
      equivariantRootedSplitFactorWeight vertices permutation fixed
        (equivariantRootedBlockPartitionsToSplit permutation ⟨block, partition⟩))).sum =
      (partitions.elements.map (fun partition => rootedBlockRegionNumber vertices permutation block *
        rootedBlockPartitionFiberWeight vertices permutation block partition)).sum :=
    congrArg List.sum (List.map_congr_left (fun partition _ =>
      equivariant_rooted_block_partition_factor_weight vertices permutation fixed ⟨block, partition⟩))
  exact weights.trans ((sum_map_mul_left_nat _ _ _).trans
    (congrArg (fun n => rootedBlockRegionNumber vertices permutation block * n)
      (rooted_block_outside_pool_partition_sum vertices permutation block).symm))

end ReducibleFlow.Formal


module
public import EquivariantRootedExitFixedRootFactorization
public import EquivariantRootedExitOutsidePoolTransport
public import EquivariantRootedBlockPoolFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

theorem equivariant_pointed_coreach_pool_partition_sum (pools : FiniteListing P)
    (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (fixed : permutation.forward h = h) (poolPermutation : LabelIso P P) (exit : RootComplement h) :
    finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing pools vertices permutation h fixed poolPermutation exit⟩ =
      ((equivariantPointedPartitionListing vertices permutation h).elements.map (fun partition =>
        finiteCardinality ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩ *
          finiteCardinality ⟨equivariantPointedPartitionCoReachPoolGraphListing pools vertices permutation fixed
            partition poolPermutation exit⟩)).sum := by
  have counted := cardinality_sigma (equivariantPointedPartitionListing vertices permutation h)
    (fun partition => ⟨productListing (equivariantPointedPartitionRegionsListing vertices permutation fixed partition)
      (equivariantPointedPartitionCoReachPoolGraphListing pools vertices permutation fixed partition poolPermutation exit)⟩)
    ⟨equivariantPointedCoReachPoolComponentsListing pools vertices permutation h fixed poolPermutation exit⟩
  refine counted.trans ?_
  exact congrArg List.sum (List.map_congr_left (fun partition _ =>
    cardinality_product ⟨equivariantPointedPartitionRegionsListing vertices permutation fixed partition⟩
      ⟨equivariantPointedPartitionCoReachPoolGraphListing pools vertices permutation fixed partition poolPermutation exit⟩ _))

noncomputable def rootedExitBlockOutsidePoolNumber (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (exit : V) (block : EquivariantRootedBlock permutation h) : Nat :=
  if away : ¬ block.val.val exit then
    finiteCardinality ⟨equivariantPointedCoReachPoolComponentsListing (subtypeListing vertices block.val.val)
      (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none rfl
      (rootedBlockPoolPermutation permutation block) ⟨some ⟨exit, away⟩, by simp⟩⟩
  else 0

noncomputable def rootedExitBlockPartitionFiberWeight (vertices : FiniteListing V) (permutation : LabelIso V V)
    {h : V} (exit : V) (block : EquivariantRootedBlock permutation h)
    (partition : EquivariantPointedPartition
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none) : Nat :=
  if away : ¬ block.val.val exit then
    finiteCardinality ⟨equivariantPointedPartitionRegionsListing
      (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) rfl partition⟩ *
      finiteCardinality ⟨equivariantPointedPartitionCoReachPoolGraphListing (subtypeListing vertices block.val.val)
        (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
        (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) rfl partition
        (rootedBlockPoolPermutation permutation block) ⟨some ⟨exit, away⟩, by simp⟩⟩
  else 0

theorem equivariant_rooted_exit_block_partition_factor_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h) (exit : V)
    (data : EquivariantRootedBlockPartitions permutation h) :
    equivariantRootedExitSplitFactorWeight vertices permutation fixed exit
      (equivariantRootedBlockPartitionsToSplit permutation data) =
        rootedBlockRegionNumber vertices permutation data.fst *
          rootedExitBlockPartitionFiberWeight vertices permutation exit data.fst data.snd := by
  let split := equivariantRootedBlockPartitionsToSplit permutation data
  let invariant := equivariantRootedSplitBlockInvariant permutation split
  let outside := equivariant_rooted_split_outside_covariance permutation split
  unfold equivariantRootedExitSplitFactorWeight rootedExitBlockPartitionFiberWeight
  by_cases away : ¬ (equivariantRootedBlockPartitionsToSplit permutation data).val.fst.val exit
  · rw [dif_pos away, dif_pos (show ¬ data.fst.val.val exit from away)]
    have regions := equivariant_rooted_other_region_count vertices permutation fixed split.val invariant outside
    have pools := equivariant_rooted_exit_outside_pool_count vertices permutation split.val invariant outside exit away
    have both := congr (congrArg Nat.mul regions) pools
    exact (Nat.mul_assoc _ _ _).trans
      (congrArg (fun n : Nat => rootedBlockRegionNumber vertices permutation data.fst * n) both)
  · rw [dif_neg away, dif_neg (show ¬ ¬ data.fst.val.val exit from away), Nat.mul_zero]

theorem rooted_exit_block_outside_pool_partition_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (exit : V) (block : EquivariantRootedBlock permutation h) :
    rootedExitBlockOutsidePoolNumber vertices permutation exit block =
      ((equivariantPointedPartitionListing
        (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
        (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none).elements.map
          (rootedExitBlockPartitionFiberWeight vertices permutation exit block)).sum := by
  unfold rootedExitBlockOutsidePoolNumber rootedExitBlockPartitionFiberWeight
  by_cases away : ¬ block.val.val exit
  · simp only [dif_pos away]
    exact equivariant_pointed_coreach_pool_partition_sum (subtypeListing vertices block.val.val)
      (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) rfl
      (rootedBlockPoolPermutation permutation block) ⟨some ⟨exit, away⟩, by simp⟩
  · simp only [dif_neg away]
    exact (sum_map_zero_weights _).symm

theorem equivariant_rooted_exit_split_block_pool_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    ((equivariantRootedSplitPartitionListing vertices permutation h).elements.map
      (equivariantRootedExitSplitFactorWeight vertices permutation fixed exit)).sum =
      ((equivariantRootedBlockListing vertices permutation h).elements.map (fun block =>
        rootedBlockRegionNumber vertices permutation block *
          rootedExitBlockOutsidePoolNumber vertices permutation exit block)).sum := by
  rw [equivariant_rooted_block_partition_weighted_sum vertices permutation h]
  change ((sigmaListing (equivariantRootedBlockListing vertices permutation h)
    (fun block => equivariantPointedPartitionListing
      (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
      (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none)).elements.map
        (fun data => equivariantRootedExitSplitFactorWeight vertices permutation fixed exit
          (equivariantRootedBlockPartitionsToSplit permutation data))).sum = _
  rw [weighted_sigma_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  let partitions := equivariantPointedPartitionListing
    (optionListing (subtypeListing vertices (fun v => ¬ block.val.val v)))
    (protectedOptionLabels (rootedBlockComplementPermutation permutation block)) none
  have weights : (partitions.elements.map (fun partition =>
      equivariantRootedExitSplitFactorWeight vertices permutation fixed exit
        (equivariantRootedBlockPartitionsToSplit permutation ⟨block, partition⟩))).sum =
      (partitions.elements.map (fun partition => rootedBlockRegionNumber vertices permutation block *
        rootedExitBlockPartitionFiberWeight vertices permutation exit block partition)).sum :=
    congrArg List.sum (List.map_congr_left (fun partition _ =>
      equivariant_rooted_exit_block_partition_factor_weight vertices permutation fixed exit ⟨block, partition⟩))
  exact weights.trans ((sum_map_mul_left_nat _ _ _).trans
    (congrArg (fun n => rootedBlockRegionNumber vertices permutation block * n)
      (rooted_exit_block_outside_pool_partition_sum vertices permutation exit block).symm))

theorem actual_rooted_exit_fixed_block_pool_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) +
        (((equivariantRootedBlockListing vertices permutation h).elements.map (fun block =>
          rootedBlockRegionNumber vertices permutation block *
            rootedExitBlockOutsidePoolNumber vertices permutation exit block)).sum : Nat) := by
  have actual := actual_rooted_exit_fixed_root_block_pool_sum vertices permutation h fixed exit
  rw [sum_map_nat_cast, equivariant_rooted_exit_split_block_pool_sum vertices permutation h fixed exit] at actual
  exact actual

end ReducibleFlow.Formal


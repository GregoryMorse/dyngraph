module
public import EquivariantRootedExitStrongSplit
public import EquivariantRootedExitPoolSplit
public import EquivariantRootedFixedRootFactorization

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def equivariantRootedExitSplitFactorWeight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h) (exit : V)
    (data : EquivariantRootedSplitPartition permutation h) : Nat :=
  if away : ¬ data.val.fst.val exit then
    let invariant := equivariantRootedSplitBlockInvariant permutation data
    let outside := equivariant_rooted_split_outside_covariance permutation data
    finiteCardinality ⟨equivariantStrongRootedGraphListing (subtypeListing vertices data.val.fst.val)
      (rootedSplitPoolPermutation permutation data.val invariant) ⟨h, data.val.fst.property⟩⟩ *
      finiteCardinality ⟨equivariantRootedOtherRegionListing vertices permutation fixed
        (joinedEquivariantRootedPartition permutation fixed data.val invariant outside)⟩ *
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing (subtypeListing vertices data.val.fst.val)
        (subtypeListing vertices (fun v => ¬ data.val.fst.val v))
        (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.val.fst.val v))) data.val.snd)
        (rootedSplitOutsideHeaderOwner data.val)
        (rootedSplitComplementPermutation permutation data.val invariant)
        (rootedSplitOutsideHeadPermutation permutation data.val invariant outside)
        (rootedSplitPoolPermutation permutation data.val invariant)
        (rootedSplitOutsideHeaderOwner data.val ⟨exit, away⟩)⟩
  else 0

theorem equivariant_rooted_exit_split_fixed_factor_weight (vertices : FiniteListing V)
    (permutation : LabelIso V V) {h : V} (fixed : permutation.forward h = h) (exit : V)
    (data : EquivariantRootedSplitPartition permutation h) :
    equivariantRootedExitOutsidePartitionWeight vertices permutation exit
      ((equivariantRootedSplitPartitionLabels permutation h fixed).backward data) =
        (equivariantRootedExitSplitFactorWeight vertices permutation fixed exit data : Int) := by
  let invariant := equivariantRootedSplitBlockInvariant permutation data
  let outside := equivariant_rooted_split_outside_covariance permutation data
  let partition := joinedEquivariantRootedPartition permutation fixed data.val invariant outside
  change equivariantRootedExitOutsidePartitionWeight vertices permutation exit partition = _
  unfold equivariantRootedExitOutsidePartitionWeight equivariantRootedExitSplitFactorWeight
  by_cases inside : data.val.fst.val exit
  · have root : partition.val.owner exit = h := (joined_rooted_header_root_fiber data.val exit).mpr inside
    simp only [if_pos root, dif_neg (not_not_intro inside), Int.natCast_zero]
  · have notRoot : ¬ partition.val.owner exit = h := fun root =>
      inside ((joined_rooted_header_root_fiber data.val exit).mp root)
    simp only [if_neg notRoot, dif_pos inside]
    rw [← Int.natCast_mul]
    apply congrArg (fun n : Nat => (n : Int))
    rw [equivariant_rooted_regions_root_factor vertices permutation fixed partition,
      equivariant_rooted_split_root_region_count vertices permutation fixed data.val invariant outside,
      equivariant_rooted_exit_split_header_pool_count vertices permutation fixed data.val invariant outside exit inside]

theorem actual_rooted_exit_fixed_root_block_pool_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h : V) (fixed : permutation.forward h = h) (exit : V) :
    ((rootedGraphInvariantListing vertices (fun edges => Loopless edges ∧ RootedExit h exit edges) permutation).elements.length : Int) =
      (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) +
        ((equivariantRootedSplitPartitionListing vertices permutation h).elements.map
          (fun data => (equivariantRootedExitSplitFactorWeight vertices permutation fixed exit data : Int))).sum := by
  have relabeled := weighted_sum_relabel_integer
    (equivariantRootedHeaderPartitionListing vertices permutation h)
    (equivariantRootedSplitPartitionListing vertices permutation h)
    (equivariantRootedSplitPartitionLabels permutation h fixed)
    (equivariantRootedExitOutsidePartitionWeight vertices permutation exit)
    (fun data => equivariantRootedExitOutsidePartitionWeight vertices permutation exit
      ((equivariantRootedSplitPartitionLabels permutation h fixed).backward data))
    (fun partition => congrArg (equivariantRootedExitOutsidePartitionWeight vertices permutation exit)
      ((equivariantRootedSplitPartitionLabels permutation h fixed).left_inverse partition).symm)
  exact (rooted_exit_fixed_strong_outside_partition_sum vertices permutation h fixed exit).trans
    (congrArg (fun n : Int => (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) + n)
      (relabeled.trans (congrArg List.sum (List.map_congr_left (fun data _ =>
        equivariant_rooted_exit_split_fixed_factor_weight vertices permutation fixed exit data)))))

end ReducibleFlow.Formal


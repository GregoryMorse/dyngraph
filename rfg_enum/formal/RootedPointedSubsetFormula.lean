module
public import RootedPointedStrongSplit
public import PointedCoReachFeederRelabeling
public import SeparatedAnchorPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem root_block_pointed_pool_partition_sum (vertices : FiniteListing V) (h exit : V)
    (block : UnrootedAnchorBlock V h) (outside : ¬ block.val exit) :
    ((pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none).elements.map
      (fun partition => (finiteCardinality ⟨partitionCoReachPointedAssemblyListing
        (subtypeListing vertices block.val) (optionListing (subtypeListing vertices (fun v => ¬ block.val v)))
        partition ⟨some ⟨exit, outside⟩, by simp⟩⟩ : Int))).sum =
      IntPrefixSum ((subtypeListing vertices (fun v => ¬ block.val v)).elements.length + 1)
        (fun k => (RegionCoReachPointedAssemblyNumber (subtypeListing vertices block.val).elements.length
          (subtypeListing vertices (fun v => ¬ block.val v)).elements.length k : Int)) := by
  have counted := co_reach_pointed_partition_total_by_both_sizes
    (subtypeListing vertices block.val) (optionListing (subtypeListing vertices (fun v => ¬ block.val v)))
    none ⟨some ⟨exit, outside⟩, by simp⟩
  rw [option_listing_size, Nat.add_sub_cancel] at counted
  exact counted

noncomputable def rootedPointedSubsetWeight (vertices : FiniteListing V) (h : V)
    (block : UnrootedAnchorBlock V h) : Int :=
  (StrongRootNumber (subtypeListing vertices block.val).elements.length : Int) *
    IntPrefixSum ((subtypeListing vertices (fun v => ¬ block.val v)).elements.length + 1)
      (fun k => (RegionCoReachPointedAssemblyNumber (subtypeListing vertices block.val).elements.length
        (subtypeListing vertices (fun v => ¬ block.val v)).elements.length k : Int))

theorem rooted_exit_root_block_sum (vertices : FiniteListing V) (h exit : V) :
    (simpleLabeledCount vertices (RootedExit h exit) : Int) =
      (StrongRootNumber vertices.elements.length : Int) +
        ((unrootedAnchorBlockListing vertices h).elements.map (fun block =>
          if ¬ block.val exit then rootedPointedSubsetWeight vertices h block else 0)).sum := by
  rw [rooted_exit_strong_outside_partition_sum vertices h exit,
    rooted_header_partition_root_split_sum vertices h (rootedPointedOutsidePartitionWeight vertices h exit)]
  apply congrArg (fun count : Int => (StrongRootNumber vertices.elements.length : Int) + count)
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  by_cases outside : ¬ block.val exit
  · rw [if_pos outside]
    have terms : ∀ partition : PointedPartition (Option (AnchorSetoidComplement block)) none,
        rootedPointedOutsidePartitionWeight vertices h exit (joinRootedHeaderPartition ⟨block, partition⟩) =
          (StrongRootNumber (subtypeListing vertices block.val).elements.length : Int) *
            (finiteCardinality ⟨partitionCoReachPointedAssemblyListing (subtypeListing vertices block.val)
              (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) partition ⟨some ⟨exit, outside⟩, by simp⟩⟩ : Int) := by
      intro partition
      unfold rootedPointedOutsidePartitionWeight
      rw [if_neg (fun same => outside ((joined_rooted_header_root_fiber ⟨block, partition⟩ exit).mp same)),
        rooted_pointed_split_assembly_factor_count vertices ⟨block, partition⟩ exit outside, Int.natCast_mul]
    rw [congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)),
      sum_map_mul_left_integer, root_block_pointed_pool_partition_sum vertices h exit block outside]
    rfl
  · rw [if_neg outside]
    have inside : block.val exit := Classical.not_not.mp outside
    have terms : ∀ partition : PointedPartition (Option (AnchorSetoidComplement block)) none,
        rootedPointedOutsidePartitionWeight vertices h exit (joinRootedHeaderPartition ⟨block, partition⟩) = 0 := by
      intro partition
      unfold rootedPointedOutsidePartitionWeight
      rw [if_pos ((joined_rooted_header_root_fiber ⟨block, partition⟩ exit).mpr inside)]
    rw [congrArg List.sum (List.map_congr_left (fun partition _ => terms partition))]
    exact sum_map_zero_integer _

theorem rooted_exit_separated_root_block_sum (vertices : FiniteListing V) (h exit : V) :
    (simpleLabeledCount vertices (RootedExit h exit) : Int) =
      (StrongRootNumber vertices.elements.length : Int) +
        ((separatedAnchorBlockListing vertices h exit).elements.map
          (fun block => rootedPointedSubsetWeight vertices h block.val)).sum := by
  rw [rooted_exit_root_block_sum vertices h exit]
  exact congrArg (fun count : Int => (StrongRootNumber vertices.elements.length : Int) + count)
    (weighted_subtype_sum_integer (unrootedAnchorBlockListing vertices h)
      (fun block => ¬ block.val exit) (rootedPointedSubsetWeight vertices h)).symm

end ReducibleFlow.Formal


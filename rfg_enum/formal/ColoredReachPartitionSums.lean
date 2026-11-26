module
public import FixedMarkedSinkPoolCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

abbrev ColoredRootReachPartitionData (V : Type u) (h : V) (marked : V → Prop) :=
  Sigma (fun partition : SaturatedPointedPartition V h marked => PartitionRoot partition.val → Prop)

noncomputable def coloredRootReachPartitionListing (vertices : FiniteListing V) (h : V) (marked : V → Prop) :
    FiniteListing (ColoredRootReachPartitionData V h marked) :=
  sigmaListing (saturatedPointedPartitionListing vertices h marked) (fun partition =>
    predicateListing (partitionRootListing vertices partition.val).elements (partitionRootListing vertices partition.val).complete)

noncomputable def coloredRootReachPartitionWeight (pools : FiniteListing P) (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (k : Nat) (data : ColoredRootReachPartitionData V h marked) : Int :=
  if partitionBlockCount vertices data.fst.val = k then
    markedPartitionSign vertices data.fst.val marked *
      (finiteCardinality ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices data.fst.val
        (fun root => marked root.val) data.snd⟩ : Int)
  else 0

/-- Every pooled marked assembly is counted exactly once, by its actual reached headers; its sink-mark sign is unchanged. -/
theorem fixed_marked_sink_pool_exact_partition_sum (pools : FiniteListing P) (vertices : FiniteListing V)
    (h : V) (marked : V → Prop) (k : Nat) :
    fixedMarkedSinkPoolAssemblyCount pools vertices h marked k =
      ((coloredRootReachPartitionListing vertices h marked).elements.map
        (coloredRootReachPartitionWeight pools vertices marked k)).sum := by
  rw [fixed_marked_sink_pool_partition_sum pools vertices h marked k]
  have rows := weighted_sigma_sum_integer (saturatedPointedPartitionListing vertices h marked)
    (fun partition => predicateListing (partitionRootListing vertices partition.val).elements
      (partitionRootListing vertices partition.val).complete)
    (coloredRootReachPartitionWeight pools vertices marked k)
  have terms : ∀ partition : SaturatedPointedPartition V h marked,
      (((predicateListing (partitionRootListing vertices partition.val).elements
        (partitionRootListing vertices partition.val).complete).elements.map
        (fun required => coloredRootReachPartitionWeight pools vertices marked k ⟨partition, required⟩)).sum) =
      fixedMarkedSinkPoolPartitionWeight pools vertices marked k partition := by
    intro partition
    unfold fixedMarkedSinkPoolPartitionWeight
    by_cases same : partitionBlockCount vertices partition.val = k
    · simp only [coloredRootReachPartitionWeight, if_pos same]
      rw [sum_map_mul_left_integer, sum_map_nat_cast]
      exact congrArg (fun count : Int => markedPartitionSign vertices partition.val marked * count)
        (congrArg (fun count : Nat => (count : Int))
          (partition_marked_sink_pool_exact_reached_sum pools vertices partition.val (fun root => marked root.val)).symm)
    · simp only [coloredRootReachPartitionWeight, if_neg same]
      exact sum_map_zero_integer _
  exact (rows.trans (congrArg List.sum (List.map_congr_left (fun partition _ => terms partition)))).symm

end ReducibleFlow.Formal


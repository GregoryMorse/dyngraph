module
public import RootedPointedReach
public import RootedHeaderPoolCounting
public import PointedCoReachAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_pointed_split_header_graph_pool_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) (exit : V) (outside : ¬ data.fst.val exit) :
    finiteCardinality ⟨rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices (joinRootedHeaderPartition data))
      (rootedHeaderOwner (joinRootedHeaderPartition data)) (rootedHeaderRoot (joinRootedHeaderPartition data))
      (rootedHeaderOwner (joinRootedHeaderPartition data) exit)⟩ =
      finiteCardinality ⟨coReachPointedPoolHeaderGraphListing (subtypeListing vertices data.fst.val)
        (subtypeListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) (fun v => v ≠ none))
        (partitionRootListing (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd)
        (regionAssemblyHeaderOwner data.snd) (regionAssemblyHeaderOwner data.snd ⟨some ⟨exit, outside⟩, by simp⟩)⟩ := by
  let pools := subtypeListing vertices data.fst.val
  let tails := subtypeListing vertices (fun v => ¬ data.fst.val v)
  let heads := partitionRootListing (optionListing tails) data.snd
  let head := rootedSplitOutsideHeaderOwner data ⟨exit, outside⟩
  have reindex := root_pointed_header_count_relabel (sumListing pools tails) vertices
    (sumListing unitListing heads) (rootedHeaderListing vertices (joinRootedHeaderPartition data))
    (joinedRootedTailLabels data) (joinedRootedHeaderLabels data)
    (rootPoolHeaderOwner (rootedSplitOutsideHeaderOwner data)) (rootedHeaderOwner (joinRootedHeaderPartition data))
    (rooted_split_header_owners_commute data)
    (show (joinedRootedHeaderLabels data).forward (.inl ()) = rootedHeaderRoot (joinRootedHeaderPartition data) from rfl)
    (rooted_split_header_owners_commute data (.inr ⟨exit, outside⟩))
  have pool := root_pointed_flow_pool_count pools tails heads (rootedSplitOutsideHeaderOwner data) head
  have ordinary := co_reach_pointed_pool_header_graph_count_relabel pools tails
    (subtypeListing (optionListing tails) (fun v => v ≠ none)) heads heads
    (someNonrootLabels _) ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    (rootedSplitOutsideHeaderOwner data) (regionAssemblyHeaderOwner data.snd)
    (rooted_split_outside_header_owners_commute data) head
    (regionAssemblyHeaderOwner data.snd ⟨some ⟨exit, outside⟩, by simp⟩)
    (rooted_split_outside_header_owners_commute data ⟨exit, outside⟩)
  exact reindex.symm.trans (pool.trans ordinary)

theorem rooted_pointed_split_assembly_factor_count {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderSplitPartition V h) (exit : V) (outside : ¬ data.fst.val exit) :
    finiteCardinality ⟨productListing (rootedHeaderRegionListing vertices (joinRootedHeaderPartition data))
      (rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices (joinRootedHeaderPartition data))
        (rootedHeaderOwner (joinRootedHeaderPartition data)) (rootedHeaderRoot (joinRootedHeaderPartition data))
        (rootedHeaderOwner (joinRootedHeaderPartition data) exit))⟩ =
      StrongRootNumber (subtypeListing vertices data.fst.val).elements.length *
        finiteCardinality ⟨partitionCoReachPointedAssemblyListing (subtypeListing vertices data.fst.val)
          (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd ⟨some ⟨exit, outside⟩, by simp⟩⟩ := by
  rw [cardinality_product ⟨rootedHeaderRegionListing vertices (joinRootedHeaderPartition data)⟩
      ⟨rootPointedHeaderGraphListing vertices (rootedHeaderListing vertices (joinRootedHeaderPartition data))
        (rootedHeaderOwner (joinRootedHeaderPartition data)) (rootedHeaderRoot (joinRootedHeaderPartition data))
        (rootedHeaderOwner (joinRootedHeaderPartition data) exit)⟩,
    rooted_split_header_region_count vertices data,
    rooted_pointed_split_header_graph_pool_count vertices data exit outside,
    partition_co_reach_pointed_assembly_count (subtypeListing vertices data.fst.val)
      (optionListing (subtypeListing vertices (fun v => ¬ data.fst.val v))) data.snd ⟨some ⟨exit, outside⟩, by simp⟩,
    Nat.mul_assoc]

end ReducibleFlow.Formal


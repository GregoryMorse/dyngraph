module
public import PointedCoReachAssemblies
public import SplitReachablePoolCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem split_pointed_exit_owner_commute {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (exit : {v // v ≠ h}) (member : selected exit.val) :
    (splitJoinedRootLabels data).forward (.inl (splitSelectedHeaderOwner data ⟨exit.val, member⟩)) =
      regionAssemblyHeaderOwner (joinSplitPointedPartition data) exit :=
  split_header_owners_commute data (.inl ⟨exit.val, member⟩)

theorem split_selected_co_reach_pointed_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (exit : {v // v ≠ h}) (member : selected exit.val) :
    finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools (splitSelectedListing vertices selected)
      (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst) (splitSelectedHeaderOwner data)
      (splitSelectedHeaderOwner data ⟨exit.val, member⟩)⟩ =
      finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools
        (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
        (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
        (regionAssemblyHeaderOwner data.fst) (regionAssemblyHeaderOwner data.fst ⟨some ⟨exit.val, member⟩, by simp⟩)⟩ :=
  co_reach_pointed_pool_header_graph_count_relabel pools (splitSelectedListing vertices selected)
    (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (someNonrootLabels _) ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl) _ _ rfl

theorem split_exact_co_reach_pointed_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (exit : {v // v ≠ h}) (member : selected exit.val) :
    finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data)) (regionAssemblyHeaderOwner (joinSplitPointedPartition data))
      (regionAssemblyHeaderOwner (joinSplitPointedPartition data) exit) (fun root => selected root.val)⟩ =
      finiteCardinality ⟨coReachPointedPoolHeaderGraphListing pools
        (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
        (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
        (regionAssemblyHeaderOwner data.fst) (regionAssemblyHeaderOwner data.fst ⟨some ⟨exit.val, member⟩, by simp⟩)⟩ *
      finiteCardinality ⟨reachablePoolHeaderGraphListing (sumListing pools (splitSelectedListing vertices selected))
        (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (partitionRootListing (splitComplementListing vertices selected) data.snd) (regionAssemblyHeaderOwner data.snd)⟩ := by
  let leftTails := splitSelectedListing vertices selected
  let rightTails := subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩)
  let leftHeads := partitionRootListing (optionListing leftTails) data.fst
  let rightHeads := partitionRootListing (splitComplementListing vertices selected) data.snd
  have reindex := exact_co_reach_pointed_pool_header_graph_count_relabel pools (sumListing leftTails rightTails)
    (subtypeListing vertices (fun v => v ≠ h)) (sumListing leftHeads rightHeads)
    (partitionRootListing vertices (joinSplitPointedPartition data)) (splitTailLabels data) (splitJoinedRootLabels data)
    (Sum.map (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (split_header_owners_commute data)
    (.inl (splitSelectedHeaderOwner data ⟨exit.val, member⟩))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data) exit) (split_pointed_exit_owner_commute data exit member)
    leftSourceRequired (fun root => selected root.val) (split_header_marks_commute data)
  have counted := reindex.symm.trans (pointed_co_reach_layer_graph_count pools leftTails rightTails leftHeads rightHeads
    (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd) (splitSelectedHeaderOwner data ⟨exit.val, member⟩))
  rw [split_selected_co_reach_pointed_graph_count pools vertices data exit member] at counted
  exact counted

theorem split_exact_co_reach_pointed_assembly_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (exit : {v // v ≠ h}) (member : selected exit.val) :
    finiteCardinality ⟨partitionExactCoReachPointedAssemblyListing pools vertices (joinSplitPointedPartition data)
      exit (fun root => selected root.val)⟩ =
      finiteCardinality ⟨partitionCoReachPointedAssemblyListing pools
        (optionListing (splitSelectedListing vertices selected)) data.fst ⟨some ⟨exit.val, member⟩, by simp⟩⟩ *
      finiteCardinality ⟨partitionReachablePoolAssemblyListing (sumListing pools (splitSelectedListing vertices selected))
        (splitComplementListing vertices selected) data.snd⟩ := by
  rw [partition_exact_co_reach_pointed_assembly_count pools vertices (joinSplitPointedPartition data) exit (fun root => selected root.val),
    split_joined_block_weight StrongRootNumber vertices data, split_exact_co_reach_pointed_graph_count pools vertices data exit member,
    partition_co_reach_pointed_assembly_count pools (optionListing (splitSelectedListing vertices selected)) data.fst
      ⟨some ⟨exit.val, member⟩, by simp⟩,
    partition_reachable_pool_assembly_count (sumListing pools (splitSelectedListing vertices selected))
      (splitComplementListing vertices selected) data.snd]
  have shuffle (a b c d : Nat) : (a * b) * (c * d) = (a * c) * (b * d) := by
    calc
      (a * b) * (c * d) = a * (b * (c * d)) := Nat.mul_assoc a b (c * d)
      _ = a * (c * (b * d)) := congrArg (fun x => a * x) (Nat.mul_left_comm b c d)
      _ = (a * c) * (b * d) := (Nat.mul_assoc a c (b * d)).symm
  exact shuffle _ _ _ _

theorem split_exact_co_reach_pointed_assembly_missing_exit_zero {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (exit : {v // v ≠ h}) (missing : ¬ selected exit.val) :
    finiteCardinality ⟨partitionExactCoReachPointedAssemblyListing pools vertices (joinSplitPointedPartition data)
      exit (fun root => selected root.val)⟩ = 0 := by
  rw [partition_exact_co_reach_pointed_assembly_count pools vertices (joinSplitPointedPartition data) exit (fun root => selected root.val),
    exact_pointed_co_reach_missing_exit_zero pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data)) (regionAssemblyHeaderOwner (joinSplitPointedPartition data))
      (regionAssemblyHeaderOwner (joinSplitPointedPartition data) exit) (fun root => selected root.val)
      (fun member => missing ((join_split_pointed_partition_saturated data exit.val).mp member)), Nat.mul_zero]

end ReducibleFlow.Formal


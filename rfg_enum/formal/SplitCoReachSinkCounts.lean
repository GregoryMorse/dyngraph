module
public import CoReachSinkAssemblies
public import SplitReachablePoolCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

theorem split_selected_co_reach_sink_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools (splitSelectedListing vertices selected)
      (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst) (splitSelectedHeaderOwner data)⟩ =
      finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools
        (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
        (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
        (regionAssemblyHeaderOwner data.fst)⟩ :=
  co_reach_sink_pool_header_graph_count_relabel pools (splitSelectedListing vertices selected)
    (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (someNonrootLabels _) ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem split_exact_co_reach_sink_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨exactCoReachSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data)) (regionAssemblyHeaderOwner (joinSplitPointedPartition data))
      (fun root => selected root.val)⟩ =
      finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools
        (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
        (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
        (regionAssemblyHeaderOwner data.fst)⟩ *
      finiteCardinality ⟨reachablePoolHeaderGraphListing (sumListing pools (splitSelectedListing vertices selected))
        (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (partitionRootListing (splitComplementListing vertices selected) data.snd) (regionAssemblyHeaderOwner data.snd)⟩ := by
  let leftTails := splitSelectedListing vertices selected
  let rightTails := subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩)
  let leftHeads := partitionRootListing (optionListing leftTails) data.fst
  let rightHeads := partitionRootListing (splitComplementListing vertices selected) data.snd
  have reindex := exact_co_reach_sink_pool_header_graph_count_relabel pools (sumListing leftTails rightTails)
    (subtypeListing vertices (fun v => v ≠ h)) (sumListing leftHeads rightHeads)
    (partitionRootListing vertices (joinSplitPointedPartition data))
    (splitTailLabels data) (splitJoinedRootLabels data)
    (Sum.map (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (split_header_owners_commute data)
    leftSourceRequired (fun root => selected root.val) (split_header_marks_commute data)
  have counted := reindex.symm.trans (sink_co_reach_layer_graph_count pools leftTails rightTails leftHeads rightHeads
    (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
  rw [split_selected_co_reach_sink_graph_count pools vertices data] at counted
  exact counted

theorem split_exact_co_reach_sink_assembly_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨partitionExactCoReachSinkAssemblyListing pools vertices (joinSplitPointedPartition data)
      (fun root => selected root.val)⟩ =
      finiteCardinality ⟨partitionCoReachSinkAssemblyListing pools
        (optionListing (splitSelectedListing vertices selected)) data.fst⟩ *
      finiteCardinality ⟨partitionReachablePoolAssemblyListing (sumListing pools (splitSelectedListing vertices selected))
        (splitComplementListing vertices selected) data.snd⟩ := by
  rw [partition_exact_co_reach_sink_assembly_count pools vertices (joinSplitPointedPartition data) (fun root => selected root.val),
    split_joined_block_weight StrongRootNumber vertices data, split_exact_co_reach_sink_graph_count pools vertices data,
    partition_co_reach_sink_assembly_count pools (optionListing (splitSelectedListing vertices selected)) data.fst,
    partition_reachable_pool_assembly_count (sumListing pools (splitSelectedListing vertices selected))
      (splitComplementListing vertices selected) data.snd]
  ac_rfl

end ReducibleFlow.Formal


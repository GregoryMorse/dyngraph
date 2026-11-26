module
public import ReachableMarkedSinkLayerCounting
public import MarkedSinkPoolRegionAssemblies
public import SplitReachablePoolCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

def splitLeftSinkMarks {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot (joinSplitPointedPartition data) → Prop) : PartitionRoot data.fst → Prop :=
  fun root => marked (splitJoinedLeftRoot data root)

def splitRightSinkMarks {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot (joinSplitPointedPartition data) → Prop) : PartitionRoot data.snd → Prop :=
  fun root => marked (splitJoinedRightRoot data root)

theorem split_selected_marked_sink_pool_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot data.fst → Prop) :
    finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools (splitSelectedListing vertices selected)
      (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
      (splitSelectedHeaderOwner data) marked⟩ =
      finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools
        (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
        (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
        (regionAssemblyHeaderOwner data.fst) marked⟩ :=
  reachable_marked_sink_pool_graph_count_relabel pools (splitSelectedListing vertices selected)
    (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (someNonrootLabels _) ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)
    marked marked (fun _ => Iff.rfl)

theorem split_exact_marked_sink_pool_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot (joinSplitPointedPartition data) → Prop) :
    finiteCardinality ⟨exactMarkedSinkPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data)) (regionAssemblyHeaderOwner (joinSplitPointedPartition data))
      marked (fun root => selected root.val)⟩ =
      finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools
        (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
        (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
        (regionAssemblyHeaderOwner data.fst) (splitLeftSinkMarks data marked)⟩ *
      finiteCardinality ⟨markedSinkHeaderGraphListing
        (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (partitionRootListing (splitComplementListing vertices selected) data.snd)
        (regionAssemblyHeaderOwner data.snd) (splitRightSinkMarks data marked)⟩ *
      2 ^ ((subtypeListing (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (fun tail => ¬ splitRightSinkMarks data marked (regionAssemblyHeaderOwner data.snd tail))).elements.length *
          partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) := by
  let leftTails := splitSelectedListing vertices selected
  let rightTails := subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩)
  let leftHeads := partitionRootListing (optionListing leftTails) data.fst
  let rightHeads := partitionRootListing (splitComplementListing vertices selected) data.snd
  have marks : ∀ root, marked ((splitJoinedRootLabels data).forward root) ↔
      Sum.elim (splitLeftSinkMarks data marked) (splitRightSinkMarks data marked) root := by
    intro root
    cases root <;> exact Iff.rfl
  have reindex := exact_marked_sink_pool_graph_count_relabel pools (sumListing leftTails rightTails)
    (subtypeListing vertices (fun v => v ≠ h)) (sumListing leftHeads rightHeads)
    (partitionRootListing vertices (joinSplitPointedPartition data))
    (splitTailLabels data) (splitJoinedRootLabels data)
    (Sum.map (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (split_header_owners_commute data)
    (Sum.elim (splitLeftSinkMarks data marked) (splitRightSinkMarks data marked)) marked marks
    leftSourceRequired (fun root => selected root.val) (split_header_marks_commute data)
  have counted := reindex.symm.trans (reachable_marked_sink_layer_graph_count pools leftTails rightTails leftHeads rightHeads
    (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd)
    (splitLeftSinkMarks data marked) (splitRightSinkMarks data marked))
  rw [split_selected_marked_sink_pool_graph_count pools vertices data] at counted
  exact counted

theorem split_exact_marked_sink_pool_assembly_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot (joinSplitPointedPartition data) → Prop) :
    finiteCardinality ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices (joinSplitPointedPartition data)
      marked (fun root => selected root.val)⟩ =
      finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools
        (optionListing (splitSelectedListing vertices selected)) data.fst (splitLeftSinkMarks data marked)⟩ *
      finiteCardinality ⟨partitionMarkedSinkAssemblyListing (splitComplementListing vertices selected)
        data.snd (splitRightSinkMarks data marked)⟩ *
      2 ^ ((subtypeListing (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (fun tail => ¬ splitRightSinkMarks data marked (regionAssemblyHeaderOwner data.snd tail))).elements.length *
          partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) := by
  rw [partition_exact_marked_sink_pool_assembly_count pools vertices (joinSplitPointedPartition data) marked
      (fun root => selected root.val),
    split_joined_block_weight StrongRootNumber vertices data,
    split_exact_marked_sink_pool_graph_count pools vertices data marked,
    partition_reachable_marked_sink_pool_assembly_count pools
      (optionListing (splitSelectedListing vertices selected)) data.fst (splitLeftSinkMarks data marked),
    partition_marked_sink_assembly_count (splitComplementListing vertices selected) data.snd (splitRightSinkMarks data marked)]
  ac_rfl

end ReducibleFlow.Formal


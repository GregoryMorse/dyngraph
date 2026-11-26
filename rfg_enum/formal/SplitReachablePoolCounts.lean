module
public import ReachableHeaderLayerCounting
public import PoolHeaderRelabeling
public import PooledRegionAssemblies
public import SplitPartitionHeaderGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

def someNonrootLabels (V : Type u) : LabelIso V {v : Option V // v ≠ none} where
  forward := fun v => ⟨some v, by simp⟩
  backward := fun v => optionNonrootValue v.val v.property
  left_inverse := fun _ => rfl
  right_inverse := fun v => Subtype.ext (option_nonroot_value_some v.val v.property).symm

theorem split_selected_pool_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨reachablePoolHeaderGraphListing pools (splitSelectedListing vertices selected)
      (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst) (splitSelectedHeaderOwner data)⟩ =
        finiteCardinality ⟨reachablePoolHeaderGraphListing pools
          (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
          (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
          (regionAssemblyHeaderOwner data.fst)⟩ :=
  reachable_pool_header_graph_count_relabel pools (splitSelectedListing vertices selected)
    (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (someNonrootLabels _) ⟨id, id, fun _ => rfl, fun _ => rfl⟩ _ _ (fun _ => rfl)

theorem split_exact_pool_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨exactPoolHeaderGraphListing pools (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data)) (regionAssemblyHeaderOwner (joinSplitPointedPartition data))
      (fun root => selected root.val)⟩ =
        finiteCardinality ⟨reachablePoolHeaderGraphListing pools
          (subtypeListing (optionListing (splitSelectedListing vertices selected)) (fun v => v ≠ none))
          (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
          (regionAssemblyHeaderOwner data.fst)⟩ *
        finiteCardinality ⟨acyclicHeaderGraphListing
          (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
          (partitionRootListing (splitComplementListing vertices selected) data.snd) (regionAssemblyHeaderOwner data.snd)⟩ *
        2 ^ (((splitComplementListing vertices selected).elements.length - 1) *
          partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) := by
  let leftTails := splitSelectedListing vertices selected
  let rightTails := subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩)
  let leftHeads := partitionRootListing (optionListing leftTails) data.fst
  let rightHeads := partitionRootListing (splitComplementListing vertices selected) data.snd
  have reindex := exact_pool_header_graph_count_relabel pools (sumListing leftTails rightTails)
    (subtypeListing vertices (fun v => v ≠ h)) (sumListing leftHeads rightHeads)
    (partitionRootListing vertices (joinSplitPointedPartition data))
    (splitTailLabels data) (splitJoinedRootLabels data)
    (Sum.map (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (split_header_owners_commute data)
    leftSourceRequired (fun root => selected root.val) (split_header_marks_commute data)
  have counted := reindex.symm.trans (reachable_header_layer_graph_count pools leftTails rightTails leftHeads rightHeads
    (splitSelectedHeaderOwner data) (regionAssemblyHeaderOwner data.snd))
  have tails : rightTails.elements.length = (splitComplementListing vertices selected).elements.length - 1 :=
    allowed_one_length (splitComplementListing vertices selected) ⟨h, outside⟩
  rw [tails, split_selected_pool_graph_count pools vertices data] at counted
  exact counted

theorem split_exact_pool_assembly_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (pools : FiniteListing P) (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨partitionExactPoolAssemblyListing pools vertices (joinSplitPointedPartition data)
      (fun root => selected root.val)⟩ =
        finiteCardinality ⟨partitionReachablePoolAssemblyListing pools
          (optionListing (splitSelectedListing vertices selected)) data.fst⟩ *
        finiteCardinality ⟨partitionRegionAssemblyListing (splitComplementListing vertices selected) data.snd⟩ *
        2 ^ (((splitComplementListing vertices selected).elements.length - 1) *
          partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) := by
  rw [partition_exact_pool_assembly_count pools vertices (joinSplitPointedPartition data) (fun root => selected root.val),
    split_joined_block_weight StrongRootNumber vertices data, split_exact_pool_graph_count pools vertices data,
    partition_reachable_pool_assembly_count pools (optionListing (splitSelectedListing vertices selected)) data.fst,
    partition_region_assembly_count (splitComplementListing vertices selected) data.snd]
  ac_rfl

end ReducibleFlow.Formal


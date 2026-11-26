module
public import SplitPartitionHeaderGraphs
public import SubsetCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem partition_source_event_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (required : PartitionRoot partition → Prop) :
    finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices partition)
      (partitionRootListing vertices partition)
      (fun assembly head => Source (headerCondensation (regionAssemblyHeaderOwner partition) assembly.snd.val) head)
      required⟩ =
        finiteCardinality ⟨partitionRegionListing vertices partition⟩ *
          finiteCardinality ⟨markedSourceHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
            (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) required⟩ := by
  let population := partitionRegionAssemblyListing vertices partition
  let roots := partitionRootListing vertices partition
  let graphs := markedSourceHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h)) roots
    (regionAssemblyHeaderOwner partition) required
  let data := productListing (partitionRegionListing vertices partition) graphs
  have counted := cardinality_bijection
    ⟨selectedEventListing population roots
      (fun assembly head => Source (headerCondensation (regionAssemblyHeaderOwner partition) assembly.snd.val) head)
      required⟩ ⟨data⟩
    (fun assembly => (assembly.val.fst, ⟨assembly.val.snd,
      fun head marked => assembly.property head (roots.complete head) marked⟩))
    (fun choices => ⟨(choices.fst, choices.snd.val), fun head _ marked => choices.snd.property head marked⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Prod.ext rfl (Subtype.ext rfl))
  exact counted.trans (cardinality_product ⟨partitionRegionListing vertices partition⟩ ⟨graphs⟩ ⟨data⟩)

theorem split_selected_region_assembly_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices (joinSplitPointedPartition data))
      (partitionRootListing vertices (joinSplitPointedPartition data))
      (fun assembly head => Source
        (headerCondensation (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) assembly.snd.val) head)
      (fun root => selected root.val)⟩ =
        finiteCardinality ⟨partitionRegionListing (optionListing (splitSelectedListing vertices selected)) data.fst⟩ *
          finiteCardinality ⟨partitionRegionAssemblyListing (splitComplementListing vertices selected) data.snd⟩ *
            2 ^ ((splitSelectedListing vertices selected).elements.length *
              partitionBlockCount (splitComplementListing vertices selected) data.snd) := by
  rw [partition_source_event_count vertices (joinSplitPointedPartition data) (fun root => selected root.val),
    partition_region_count vertices (joinSplitPointedPartition data),
    split_joined_block_weight StrongRootNumber vertices data,
    split_marked_header_graph_count vertices data,
    partition_region_count (optionListing (splitSelectedListing vertices selected)) data.fst,
    partition_region_assembly_count (splitComplementListing vertices selected) data.snd]
  simp only [Nat.mul_assoc]

noncomputable def selectedJoinedRootLabels {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) :
    LabelIso (PartitionRoot data.fst)
      {root : PartitionRoot (joinSplitPointedPartition data) // selected root.val} where
  forward := fun root => ⟨splitJoinedLeftRoot data root, (optionNonrootValue root.val root.property.1).property⟩
  backward := fun root =>
    ⟨some ⟨root.val.val, root.property⟩, by simp,
      (ordinary_pointed_owner_some data.fst ⟨root.val.val, root.property⟩).trans
        (congrArg some (Subtype.ext
          ((join_split_pointed_owner_selected data ⟨root.val.val, root.property⟩).symm.trans root.val.property.2)))⟩
  left_inverse := fun root => Subtype.ext (option_nonroot_value_some root.val root.property.1).symm
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem split_selected_header_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    selectionSize (partitionRootListing vertices (joinSplitPointedPartition data)).elements
      (fun root => selected root.val) =
        partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst := by
  rw [← selection_size_listing]
  exact (bijection_listing_length
    (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst)
    (subtypeListing (partitionRootListing vertices (joinSplitPointedPartition data)) (fun root => selected root.val))
    (selectedJoinedRootLabels data).forward (selectedJoinedRootLabels data).backward
    (selectedJoinedRootLabels data).left_inverse (selectedJoinedRootLabels data).right_inverse).symm

end ReducibleFlow.Formal


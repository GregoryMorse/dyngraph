module
public import HeaderSinkRelabeling
public import SelectedRegionAssemblyCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev PartitionMarkedSinkAssembly {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) :=
  PartitionRegions partition × MarkedSinkHeaderGraph (regionAssemblyHeaderOwner partition) marked

noncomputable def partitionMarkedSinkAssemblyListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    FiniteListing (PartitionMarkedSinkAssembly partition marked) :=
  productListing (partitionRegionListing vertices partition)
    (markedSinkHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked)

theorem partition_marked_sink_assembly_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices partition marked⟩ =
      blockWeight StrongRootNumber vertices partition *
        finiteCardinality ⟨markedSinkHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
          (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩ := by
  rw [cardinality_product ⟨partitionRegionListing vertices partition⟩
    ⟨markedSinkHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices partition) (regionAssemblyHeaderOwner partition) marked⟩,
    partition_region_count]

theorem partition_sink_event_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨selectedEventListing (partitionRegionAssemblyListing vertices partition)
      (partitionRootListing vertices partition)
      (fun assembly head => Sink (headerCondensation (regionAssemblyHeaderOwner partition) assembly.snd.val) head)
      marked⟩ = finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices partition marked⟩ := by
  let population := partitionRegionAssemblyListing vertices partition
  let roots := partitionRootListing vertices partition
  exact cardinality_bijection _ _
    (fun assembly => (assembly.val.fst, ⟨assembly.val.snd,
      fun head mark => assembly.property head (roots.complete head) mark⟩))
    (fun choices => ⟨(choices.fst, choices.snd.val), fun head _ mark => choices.snd.property head mark⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Prod.ext rfl (Subtype.ext rfl))

theorem split_marked_sink_header_graph_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨markedSinkHeaderGraphListing (subtypeListing vertices (fun v => v ≠ h))
      (partitionRootListing vertices (joinSplitPointedPartition data))
      (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) (fun root => selected root.val)⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing
        (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
        (partitionRootListing (splitComplementListing vertices selected) data.snd) (regionAssemblyHeaderOwner data.snd)⟩ *
          2 ^ (((splitComplementListing vertices selected).elements.length - 1) *
            partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) := by
  let markedTails := splitSelectedListing vertices selected
  let unmarkedTails := subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩)
  let markedHeads := partitionRootListing (optionListing markedTails) data.fst
  let unmarkedHeads := partitionRootListing (splitComplementListing vertices selected) data.snd
  let tails := (sumSwapLabels _ _).trans (splitTailLabels data)
  let heads := (sumSwapLabels _ _).trans (splitJoinedRootLabels data)
  have owners : ∀ tail, heads.forward
      (Sum.map (regionAssemblyHeaderOwner data.snd) (splitSelectedHeaderOwner data) tail) =
        regionAssemblyHeaderOwner (joinSplitPointedPartition data) (tails.forward tail) := by
    intro tail
    cases tail with
    | inl tail => exact split_header_owners_commute data (.inr tail)
    | inr tail => exact split_header_owners_commute data (.inl tail)
  have marks : ∀ head, selected (heads.forward head).val ↔ rightSinkRequired head := by
    intro head
    cases head with
    | inl head => exact split_header_marks_commute data (.inr head)
    | inr head => exact split_header_marks_commute data (.inl head)
  have reindex := marked_sink_header_graph_count_relabel
    (sumListing unmarkedTails markedTails) (subtypeListing vertices (fun v => v ≠ h))
    (sumListing unmarkedHeads markedHeads) (partitionRootListing vertices (joinSplitPointedPartition data))
    tails heads (Sum.map (regionAssemblyHeaderOwner data.snd) (splitSelectedHeaderOwner data))
    (regionAssemblyHeaderOwner (joinSplitPointedPartition data)) owners
    rightSinkRequired (fun root => selected root.val) marks
  have counted := reindex.symm.trans (header_sink_layer_graph_count unmarkedTails markedTails unmarkedHeads markedHeads
    (regionAssemblyHeaderOwner data.snd) (splitSelectedHeaderOwner data))
  have size : unmarkedTails.elements.length = (splitComplementListing vertices selected).elements.length - 1 :=
    allowed_one_length (splitComplementListing vertices selected) ⟨h, outside⟩
  rw [size] at counted
  exact counted

theorem split_marked_sink_region_assembly_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    finiteCardinality ⟨partitionMarkedSinkAssemblyListing vertices (joinSplitPointedPartition data)
      (fun root => selected root.val)⟩ =
        finiteCardinality ⟨partitionRegionListing (optionListing (splitSelectedListing vertices selected)) data.fst⟩ *
          finiteCardinality ⟨partitionRegionAssemblyListing (splitComplementListing vertices selected) data.snd⟩ *
            2 ^ (((splitComplementListing vertices selected).elements.length - 1) *
              partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst) := by
  rw [partition_marked_sink_assembly_count vertices (joinSplitPointedPartition data) (fun root => selected root.val),
    split_joined_block_weight StrongRootNumber vertices data, split_marked_sink_header_graph_count vertices data,
    partition_region_count (optionListing (splitSelectedListing vertices selected)) data.fst,
    partition_region_assembly_count (splitComplementListing vertices selected) data.snd]
  ac_rfl

end ReducibleFlow.Formal


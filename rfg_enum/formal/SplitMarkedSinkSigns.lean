module
public import ColoredAssemblyTails
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem split_joined_marked_header_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot (joinSplitPointedPartition data) → Prop) :
    selectionSize (partitionRootListing vertices (joinSplitPointedPartition data)).elements marked =
      selectionSize (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst).elements
        (splitLeftSinkMarks data marked) +
      selectionSize (partitionRootListing (splitComplementListing vertices selected) data.snd).elements
        (splitRightSinkMarks data marked) := by
  let left := partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst
  let right := partitionRootListing (splitComplementListing vertices selected) data.snd
  have reindex := selection_size_marked_relabel (sumListing left right)
    (partitionRootListing vertices (joinSplitPointedPartition data)) (splitJoinedRootLabels data)
    (Sum.elim (splitLeftSinkMarks data marked) (splitRightSinkMarks data marked)) marked
    (by intro root; cases root <;> exact Iff.rfl)
  exact reindex.symm.trans (selection_size_marked_sum left right _ _)

theorem split_joined_marked_sink_sign {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : PartitionRoot (joinSplitPointedPartition data) → Prop) :
    AlternatingSign (selectionSize (partitionRootListing vertices (joinSplitPointedPartition data)).elements marked) =
      AlternatingSign (selectionSize (partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst).elements
        (splitLeftSinkMarks data marked)) *
      AlternatingSign (selectionSize (partitionRootListing (splitComplementListing vertices selected) data.snd).elements
        (splitRightSinkMarks data marked)) := by
  rw [split_joined_marked_header_count vertices data marked, alternating_sign_add]

theorem split_colored_marked_partition_sign {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) (marked : V → Prop) :
    markedPartitionSign vertices (joinSplitPointedPartition data) marked =
      markedPartitionSign (optionListing (splitSelectedListing vertices selected)) data.fst (splitSelectedVertexColor marked) *
      markedPartitionSign (splitComplementListing vertices selected) data.snd (splitComplementVertexColor marked) := by
  unfold markedPartitionSign
  rw [split_joined_marked_sink_sign vertices data (fun root => marked root.val),
    split_left_sink_marks_vertex_color data marked, split_right_sink_marks_vertex_color data marked]

end ReducibleFlow.Formal


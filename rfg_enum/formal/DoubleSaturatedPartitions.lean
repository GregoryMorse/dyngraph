module
public import ColoredAssemblyTails

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev DoubleSaturatedPartition (V : Type u) (h : V) (selected marked : V → Prop) :=
  {partition : SaturatedPointedPartition V h selected //
    ∀ vertex, marked (partition.val.owner vertex) ↔ marked vertex}

abbrev SplitColoredPartitionData (V : Type u) (h : V) (selected : V → Prop) (outside : ¬ selected h)
    (marked : V → Prop) :=
  SaturatedPointedPartition (Option {v : V // selected v}) none (splitSelectedVertexColor marked) ×
    SaturatedPointedPartition {v : V // ¬ selected v} ⟨h, outside⟩ (splitComplementVertexColor marked)

theorem join_split_colored_partition_saturated {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (marked : V → Prop) (data : SplitColoredPartitionData V h selected outside marked) :
    ∀ vertex, marked ((joinSplitPointedPartition (data.fst.val, data.snd.val)).owner vertex) ↔ marked vertex := by
  intro vertex
  change marked (joinSplitPointedOwner (data.fst.val, data.snd.val) vertex) ↔ marked vertex
  classical
  by_cases chosen : selected vertex
  · rw [join_split_pointed_owner_selected (data.fst.val, data.snd.val) ⟨vertex, chosen⟩]
    have same := data.fst.property (some ⟨vertex, chosen⟩)
    rw [ordinary_pointed_owner_some] at same
    exact same
  · rw [join_split_pointed_owner_complement (data.fst.val, data.snd.val) ⟨vertex, chosen⟩]
    exact data.snd.property ⟨vertex, chosen⟩

noncomputable def splitDoubleSaturatedPartition {h : V} {selected marked : V → Prop} (outside : ¬ selected h)
    (partition : DoubleSaturatedPartition V h selected marked) : SplitColoredPartitionData V h selected outside marked := by
  let data := splitSaturatedPointedPartition outside partition.val
  have same : joinSplitPointedPartition data = partition.val.val :=
    congrArg Subtype.val (join_split_saturated_pointed_partition outside partition.val)
  have colors : ∀ vertex, marked ((joinSplitPointedPartition data).owner vertex) ↔ marked vertex := by
    rw [same]
    exact partition.property
  exact (⟨data.fst, split_selected_color_saturated data marked colors⟩,
    ⟨data.snd, split_complement_color_saturated data marked colors⟩)

noncomputable def joinSplitColoredPartition {h : V} {selected : V → Prop} {outside : ¬ selected h}
    {marked : V → Prop} (data : SplitColoredPartitionData V h selected outside marked) :
    DoubleSaturatedPartition V h selected marked :=
  ⟨joinSplitSaturatedPartition (data.fst.val, data.snd.val), join_split_colored_partition_saturated marked data⟩

theorem join_split_double_saturated_partition {h : V} {selected marked : V → Prop} (outside : ¬ selected h)
    (partition : DoubleSaturatedPartition V h selected marked) :
    joinSplitColoredPartition (splitDoubleSaturatedPartition outside partition) = partition :=
  Subtype.ext (join_split_saturated_pointed_partition outside partition.val)

theorem split_join_colored_partition {h : V} {selected : V → Prop} {outside : ¬ selected h} {marked : V → Prop}
    (data : SplitColoredPartitionData V h selected outside marked) :
    splitDoubleSaturatedPartition outside (joinSplitColoredPartition data) = data := by
  have same := split_join_saturated_pointed_partition outside (data.fst.val, data.snd.val)
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst same)
  · exact Subtype.ext (congrArg Prod.snd same)

noncomputable def doubleSaturatedPartitionLabels {h : V} {selected marked : V → Prop} (outside : ¬ selected h) :
    LabelIso (DoubleSaturatedPartition V h selected marked) (SplitColoredPartitionData V h selected outside marked) where
  forward := splitDoubleSaturatedPartition outside
  backward := joinSplitColoredPartition
  left_inverse := join_split_double_saturated_partition outside
  right_inverse := split_join_colored_partition

noncomputable def doubleSaturatedPartitionListing (vertices : FiniteListing V) (h : V) (selected marked : V → Prop) :
    FiniteListing (DoubleSaturatedPartition V h selected marked) :=
  subtypeListing (saturatedPointedPartitionListing vertices h selected)
    (fun partition => ∀ vertex, marked (partition.val.owner vertex) ↔ marked vertex)

noncomputable def splitColoredPartitionListing {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (vertices : FiniteListing V) (marked : V → Prop) : FiniteListing (SplitColoredPartitionData V h selected outside marked) :=
  productListing
    (saturatedPointedPartitionListing (optionListing (splitSelectedListing vertices selected)) none (splitSelectedVertexColor marked))
    (saturatedPointedPartitionListing (splitComplementListing vertices selected) ⟨h, outside⟩ (splitComplementVertexColor marked))

end ReducibleFlow.Formal


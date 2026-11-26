module
public import ColoredReachPartitionSums
public import DoubleSaturatedPartitions
public import SplitColoredSinkCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

abbrev ColoredSaturatedReachPartitionData (V : Type u) (h : V) (marked : V → Prop) :=
  Sigma (fun selected : {S : V → Prop // ¬ S h} => DoubleSaturatedPartition V h selected.val marked)

noncomputable def coloredReachToSaturated {h : V} {marked : V → Prop}
    (data : ColoredRootReachPartitionData V h marked) : ColoredSaturatedReachPartitionData V h marked :=
  let original := markToSaturatedPartition ⟨data.fst.val, data.snd⟩
  ⟨original.fst, ⟨original.snd, data.fst.property⟩⟩

def coloredSaturatedToReach {h : V} {marked : V → Prop}
    (data : ColoredSaturatedReachPartitionData V h marked) : ColoredRootReachPartitionData V h marked :=
  ⟨⟨data.snd.val.val, data.snd.property⟩, fun root => data.fst.val root.val⟩

theorem colored_reach_saturated_reach_roundtrip {h : V} {marked : V → Prop}
    (data : ColoredRootReachPartitionData V h marked) :
    coloredSaturatedToReach (coloredReachToSaturated data) = data := by
  rcases data with ⟨⟨partition, colors⟩, required⟩
  change (⟨⟨partition, colors⟩, fun root => markedPointedVertices partition required root.val⟩ :
    ColoredRootReachPartitionData V h marked) = ⟨⟨partition, colors⟩, required⟩
  have same : (fun root : PartitionRoot partition => markedPointedVertices partition required root.val) = required :=
    funext (marked_pointed_vertices_at_header partition required)
  rw [same]

def forgetColoredSaturatedReach {h : V} {marked : V → Prop}
    (data : ColoredSaturatedReachPartitionData V h marked) :
    {S : V → Prop // ¬ S h} × PointedPartition V h := (data.fst, data.snd.val.val)

theorem forget_colored_saturated_reach_injective {h : V} {marked : V → Prop}
    (first second : ColoredSaturatedReachPartitionData V h marked)
    (same : forgetColoredSaturatedReach first = forgetColoredSaturatedReach second) : first = second := by
  rcases first with ⟨firstSet, firstPartition⟩
  rcases second with ⟨secondSet, secondPartition⟩
  have sets : firstSet = secondSet := congrArg Prod.fst same
  cases sets
  have partitions : firstPartition = secondPartition := Subtype.ext (Subtype.ext (congrArg Prod.snd same))
  cases partitions
  rfl

theorem colored_saturated_reach_saturated_roundtrip {h : V} {marked : V → Prop}
    (data : ColoredSaturatedReachPartitionData V h marked) :
    coloredReachToSaturated (coloredSaturatedToReach data) = data := by
  apply forget_colored_saturated_reach_injective
  apply Prod.ext
  · exact Subtype.ext (saturated_marked_vertices_recover ⟨data.fst, data.snd.val⟩)
  · rfl

noncomputable def coloredReachSaturatedLabels (V : Type u) (h : V) (marked : V → Prop) :
    LabelIso (ColoredRootReachPartitionData V h marked) (ColoredSaturatedReachPartitionData V h marked) where
  forward := coloredReachToSaturated
  backward := coloredSaturatedToReach
  left_inverse := colored_reach_saturated_reach_roundtrip
  right_inverse := colored_saturated_reach_saturated_roundtrip

abbrev ColoredSplitReachPartitionData (V : Type u) (h : V) (marked : V → Prop) :=
  Sigma (fun selected : {S : V → Prop // ¬ S h} =>
    SplitColoredPartitionData V h selected.val selected.property marked)

noncomputable def coloredSaturatedToSplit {h : V} {marked : V → Prop}
    (data : ColoredSaturatedReachPartitionData V h marked) : ColoredSplitReachPartitionData V h marked :=
  ⟨data.fst, splitDoubleSaturatedPartition data.fst.property data.snd⟩

noncomputable def coloredSplitToSaturated {h : V} {marked : V → Prop}
    (data : ColoredSplitReachPartitionData V h marked) : ColoredSaturatedReachPartitionData V h marked :=
  ⟨data.fst, joinSplitColoredPartition data.snd⟩

theorem colored_saturated_split_roundtrip {h : V} {marked : V → Prop}
    (data : ColoredSaturatedReachPartitionData V h marked) :
    coloredSplitToSaturated (coloredSaturatedToSplit data) = data := by
  rcases data with ⟨selected, partition⟩
  change (⟨selected, joinSplitColoredPartition (splitDoubleSaturatedPartition selected.property partition)⟩ :
    ColoredSaturatedReachPartitionData V h marked) = ⟨selected, partition⟩
  rw [join_split_double_saturated_partition]

theorem colored_split_saturated_roundtrip {h : V} {marked : V → Prop}
    (data : ColoredSplitReachPartitionData V h marked) :
    coloredSaturatedToSplit (coloredSplitToSaturated data) = data := by
  rcases data with ⟨selected, partition⟩
  change (⟨selected, splitDoubleSaturatedPartition selected.property (joinSplitColoredPartition partition)⟩ :
    ColoredSplitReachPartitionData V h marked) = ⟨selected, partition⟩
  rw [split_join_colored_partition]

noncomputable def coloredSaturatedSplitLabels (V : Type u) (h : V) (marked : V → Prop) :
    LabelIso (ColoredSaturatedReachPartitionData V h marked) (ColoredSplitReachPartitionData V h marked) where
  forward := coloredSaturatedToSplit
  backward := coloredSplitToSaturated
  left_inverse := colored_saturated_split_roundtrip
  right_inverse := colored_split_saturated_roundtrip

noncomputable def coloredReachSplitLabels (V : Type u) (h : V) (marked : V → Prop) :
    LabelIso (ColoredRootReachPartitionData V h marked) (ColoredSplitReachPartitionData V h marked) :=
  (coloredReachSaturatedLabels V h marked).trans (coloredSaturatedSplitLabels V h marked)

noncomputable def coloredSplitReachPartitionListing (vertices : FiniteListing V) (h : V) (marked : V → Prop) :
    FiniteListing (ColoredSplitReachPartitionData V h marked) :=
  sigmaListing (nonrootBlockListing vertices h) (fun selected => splitColoredPartitionListing selected.property vertices marked)

noncomputable def coloredSplitReachPartitionWeight (pools : FiniteListing P) (vertices : FiniteListing V)
    {h : V} (marked : V → Prop) (k : Nat) (data : ColoredSplitReachPartitionData V h marked) : Int :=
  let left := data.snd.fst.val
  let right := data.snd.snd.val
  let leftVertices := optionListing (splitSelectedListing vertices data.fst.val)
  let rightVertices := splitComplementListing vertices data.fst.val
  if partitionBlockCount leftVertices left + partitionBlockCount rightVertices right = k then
    (markedPartitionSign leftVertices left (splitSelectedVertexColor marked) *
      (finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing pools leftVertices left
        (fun root => splitSelectedVertexColor marked root.val)⟩ : Int)) *
    (markedPartitionSign rightVertices right (splitComplementVertexColor marked) *
      (finiteCardinality ⟨partitionMarkedSinkAssemblyListing rightVertices right
        (fun root => splitComplementVertexColor marked root.val)⟩ : Int)) *
    (2 ^ (((splitComplementListing rightVertices (splitComplementVertexColor marked)).elements.length - 1) *
      partitionBlockCount leftVertices left) : Nat)
  else 0

theorem colored_split_reach_partition_weight_exact {h : V} {marked : V → Prop} (markOutside : ¬ marked h)
    (pools : FiniteListing P) (vertices : FiniteListing V) (k : Nat)
    (data : ColoredSplitReachPartitionData V h marked) :
    coloredRootReachPartitionWeight pools vertices marked k ((coloredReachSplitLabels V h marked).backward data) =
      coloredSplitReachPartitionWeight pools vertices marked k data := by
  let pair := (data.snd.fst.val, data.snd.snd.val)
  change (if partitionBlockCount vertices (joinSplitPointedPartition pair) = k then
    markedPartitionSign vertices (joinSplitPointedPartition pair) marked *
      (finiteCardinality ⟨partitionExactMarkedSinkPoolAssemblyListing pools vertices (joinSplitPointedPartition pair)
        (fun root => marked root.val) (fun root => data.fst.val root.val)⟩ : Int) else 0) = _
  rw [split_joined_partition_root_count vertices pair,
    split_colored_exact_sink_pool_signed_count pools vertices pair marked markOutside
      (join_split_colored_partition_saturated marked data.snd)]
  rfl

theorem fixed_marked_sink_pool_colored_split_sum {h : V} {marked : V → Prop} (markOutside : ¬ marked h)
    (pools : FiniteListing P) (vertices : FiniteListing V) (k : Nat) :
    fixedMarkedSinkPoolAssemblyCount pools vertices h marked k =
      ((coloredSplitReachPartitionListing vertices h marked).elements.map
        (coloredSplitReachPartitionWeight pools vertices marked k)).sum := by
  rw [fixed_marked_sink_pool_exact_partition_sum pools vertices h marked k]
  let iso := coloredReachSplitLabels V h marked
  have reindex := weighted_sum_relabel_integer (coloredRootReachPartitionListing vertices h marked)
    (coloredSplitReachPartitionListing vertices h marked) iso
    (coloredRootReachPartitionWeight pools vertices marked k)
    (fun data => coloredRootReachPartitionWeight pools vertices marked k (iso.backward data))
    (fun data => congrArg (coloredRootReachPartitionWeight pools vertices marked k) (iso.left_inverse data).symm)
  exact reindex.trans (congrArg List.sum (List.map_congr_left
    (fun data _ => colored_split_reach_partition_weight_exact markOutside pools vertices k data)))

end ReducibleFlow.Formal


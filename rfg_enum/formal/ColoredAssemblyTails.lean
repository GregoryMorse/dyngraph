module
public import FixedMarkedSinkCounting
public import SplitReachableMarkedSinkCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def coloredUnmarkedTailLabels {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (partition : SaturatedPointedPartition V h marked) :
    LabelIso
      {tail : {v : V // v ≠ h} // ¬ marked (regionAssemblyHeaderOwner partition.val tail).val}
      {tail : {v : V // ¬ marked v} // tail ≠ ⟨h, outside⟩} where
  forward := fun tail =>
    ⟨⟨tail.val.val, fun mark => tail.property ((partition.property tail.val.val).mpr mark)⟩,
      fun same => tail.val.property (congrArg Subtype.val same)⟩
  backward := fun tail =>
    ⟨⟨tail.val.val, fun same => tail.property (Subtype.ext same)⟩,
      fun mark => tail.val.property ((partition.property tail.val.val).mp mark)⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem colored_unmarked_tail_count {h : V} {marked : V → Prop} (outside : ¬ marked h)
    (vertices : FiniteListing V) (partition : SaturatedPointedPartition V h marked) :
    (subtypeListing (subtypeListing vertices (fun v => v ≠ h))
      (fun tail => ¬ marked (regionAssemblyHeaderOwner partition.val tail).val)).elements.length =
        (splitComplementListing vertices marked).elements.length - 1 := by
  let source := subtypeListing (subtypeListing vertices (fun v => v ≠ h))
    (fun tail => ¬ marked (regionAssemblyHeaderOwner partition.val tail).val)
  let target := subtypeListing (splitComplementListing vertices marked) (fun v => v ≠ ⟨h, outside⟩)
  let iso := coloredUnmarkedTailLabels outside partition
  have same := bijection_listing_length source target iso.forward iso.backward iso.left_inverse iso.right_inverse
  exact same.trans (allowed_one_length (splitComplementListing vertices marked) ⟨h, outside⟩)

def splitSelectedVertexColor {selected : V → Prop} (marked : V → Prop) : Option {v : V // selected v} → Prop
  | none => False
  | some vertex => marked vertex.val

def splitComplementVertexColor {selected : V → Prop} (marked : V → Prop) : {v : V // ¬ selected v} → Prop :=
  fun vertex => marked vertex.val

theorem split_selected_color_saturated {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (marked : V → Prop)
    (saturated : ∀ v, marked ((joinSplitPointedPartition data).owner v) ↔ marked v) :
    ∀ vertex, splitSelectedVertexColor marked (data.fst.owner vertex) ↔ splitSelectedVertexColor marked vertex := by
  intro vertex
  cases vertex with
  | none => rw [data.fst.root]
  | some vertex =>
    rw [ordinary_pointed_owner_some]
    change marked (ordinaryPointedOwner data.fst vertex).val ↔ marked vertex.val
    rw [← join_split_pointed_owner_selected data vertex]
    exact saturated vertex.val

theorem split_complement_color_saturated {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (marked : V → Prop)
    (saturated : ∀ v, marked ((joinSplitPointedPartition data).owner v) ↔ marked v) :
    ∀ vertex, splitComplementVertexColor marked (data.snd.owner vertex) ↔ splitComplementVertexColor marked vertex := by
  intro vertex
  change marked (data.snd.owner vertex).val ↔ marked vertex.val
  rw [← join_split_pointed_owner_complement data vertex]
  exact saturated vertex.val

theorem split_left_sink_marks_vertex_color {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (marked : V → Prop) :
    splitLeftSinkMarks data (fun root => marked root.val) =
      (fun root => splitSelectedVertexColor marked root.val) := by
  funext root
  rcases root with ⟨value, different, owner⟩
  cases value with
  | none => exact False.elim (different rfl)
  | some value => rfl

theorem split_right_sink_marks_vertex_color {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (marked : V → Prop) :
    splitRightSinkMarks data (fun root => marked root.val) =
      (fun root => splitComplementVertexColor marked root.val) := rfl

theorem split_unreachable_unmarked_tail_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside)
    (marked : V → Prop) (markOutside : ¬ marked h)
    (saturated : ∀ v, marked ((joinSplitPointedPartition data).owner v) ↔ marked v) :
    (subtypeListing (subtypeListing (splitComplementListing vertices selected) (fun v => v ≠ ⟨h, outside⟩))
      (fun tail => ¬ splitRightSinkMarks data (fun root => marked root.val) (regionAssemblyHeaderOwner data.snd tail))).elements.length =
        (splitComplementListing (splitComplementListing vertices selected) (splitComplementVertexColor marked)).elements.length - 1 :=
  colored_unmarked_tail_count (V := {v : V // ¬ selected v}) (h := ⟨h, outside⟩)
    (marked := splitComplementVertexColor (selected := selected) marked)
    (show ¬ splitComplementVertexColor (selected := selected) marked ⟨h, outside⟩ from markOutside)
    (splitComplementListing vertices selected)
    ⟨data.snd, split_complement_color_saturated data marked saturated⟩

end ReducibleFlow.Formal


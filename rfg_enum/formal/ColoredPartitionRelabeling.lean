module
public import FixedMarkedSinkCounting
public import FiniteMarkedSelection
public import MarkedHeaderGraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def transportColoredPartition {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v)
    (partition : SaturatedPointedPartition V h first) : SaturatedPointedPartition W j second :=
  ⟨transportPointedPartition iso roots partition.val, by
    intro v
    change second (iso.forward (partition.val.owner (iso.backward v))) ↔ second v
    rw [colors, partition.property]
    exact header_marks_backward iso first second colors v⟩

theorem transport_colored_partition_roundtrip {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v)
    (partition : SaturatedPointedPartition V h first) :
    transportColoredPartition iso.symm (label_iso_backward_root iso roots) second first
      (header_marks_backward iso first second colors)
      (transportColoredPartition iso roots first second colors partition) = partition :=
  Subtype.ext (transport_pointed_partition_roundtrip iso roots partition.val)

def coloredPartitionLabels {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (first : V → Prop) (second : W → Prop)
    (colors : ∀ v, second (iso.forward v) ↔ first v) :
    LabelIso (SaturatedPointedPartition V h first) (SaturatedPointedPartition W j second) where
  forward := transportColoredPartition iso roots first second colors
  backward := transportColoredPartition iso.symm (label_iso_backward_root iso roots) second first
    (header_marks_backward iso first second colors)
  left_inverse := transport_colored_partition_roundtrip iso roots first second colors
  right_inverse := transport_colored_partition_roundtrip iso.symm (label_iso_backward_root iso roots)
    second first (header_marks_backward iso first second colors)

theorem marked_partition_sign_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j)
    (first : V → Prop) (second : W → Prop) (colors : ∀ v, second (iso.forward v) ↔ first v)
    (partition : PointedPartition V h) :
    markedPartitionSign source partition first =
      markedPartitionSign target (transportPointedPartition iso roots partition) second := by
  unfold markedPartitionSign
  apply congrArg AlternatingSign
  exact selection_size_marked_relabel (partitionRootListing source partition)
    (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionRootLabels iso roots partition) (fun root => first root.val) (fun root => second root.val)
    (fun root => colors root.val)

end ReducibleFlow.Formal


module
public import SplitPointedPartitions
public import WeightedSelectionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev RootMarkedPointedPartition (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => PartitionRoot partition → Prop)

abbrev MarkedSaturatedPartitionData (V : Type u) (h : V) :=
  Sigma (fun selected : {S : V → Prop // ¬ S h} => SaturatedPointedPartition V h selected.val)

noncomputable def markedPointedVertices {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) (v : V) : Prop :=
  if different : v ≠ h then marked (partitionBlock partition v different) else False

theorem marked_pointed_vertices_root {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) : ¬ markedPointedVertices partition marked h := by
  unfold markedPointedVertices
  rw [dif_neg (show ¬ h ≠ h from fun different => different rfl)]
  exact fun impossible => impossible

theorem marked_pointed_vertices_saturated {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) (v : V) :
    markedPointedVertices partition marked (partition.owner v) ↔ markedPointedVertices partition marked v := by
  by_cases different : v ≠ h
  · rw [markedPointedVertices, dif_pos (partition.noRoot v different), markedPointedVertices, dif_pos different]
    apply Iff.of_eq
    exact congrArg marked (Subtype.ext (partition.idempotent v))
  · have same : v = h := Classical.not_not.mp different
    rw [same, partition.root]

theorem marked_pointed_vertices_at_header {h : V} (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) (root : PartitionRoot partition) :
    markedPointedVertices partition marked root.val = marked root := by
  rw [markedPointedVertices, dif_pos root.property.1]
  exact congrArg marked (Subtype.ext root.property.2)

noncomputable def markToSaturatedPartition {h : V} (data : RootMarkedPointedPartition V h) :
    MarkedSaturatedPartitionData V h :=
  ⟨⟨markedPointedVertices data.fst data.snd, marked_pointed_vertices_root data.fst data.snd⟩,
    ⟨data.fst, marked_pointed_vertices_saturated data.fst data.snd⟩⟩

def saturatedToMarkedPartition {h : V} (data : MarkedSaturatedPartitionData V h) :
    RootMarkedPointedPartition V h := ⟨data.snd.val, fun root => data.fst.val root.val⟩

theorem marked_saturated_marked_partition {h : V} (data : RootMarkedPointedPartition V h) :
    saturatedToMarkedPartition (markToSaturatedPartition data) = data := by
  rcases data with ⟨partition, marked⟩
  change (⟨partition, fun root => markedPointedVertices partition marked root.val⟩ :
    RootMarkedPointedPartition V h) = ⟨partition, marked⟩
  have same : (fun root : PartitionRoot partition => markedPointedVertices partition marked root.val) = marked :=
    funext (marked_pointed_vertices_at_header partition marked)
  rw [same]

theorem saturated_marked_vertices_recover {h : V} (data : MarkedSaturatedPartitionData V h) :
    markedPointedVertices data.snd.val (fun root => data.fst.val root.val) = data.fst.val := by
  funext v
  apply propext
  by_cases different : v ≠ h
  · rw [markedPointedVertices, dif_pos different]
    exact data.snd.property v
  · have same : v = h := Classical.not_not.mp different
    subst v
    exact ⟨fun member => False.elim (marked_pointed_vertices_root _ _ member),
      fun member => False.elim (data.fst.property member)⟩

def forgetSaturatedPartitionData {h : V} (data : MarkedSaturatedPartitionData V h) :
    {S : V → Prop // ¬ S h} × PointedPartition V h := (data.fst, data.snd.val)

theorem forget_saturated_partition_data_injective {h : V} (first second : MarkedSaturatedPartitionData V h)
    (same : forgetSaturatedPartitionData first = forgetSaturatedPartitionData second) : first = second := by
  rcases first with ⟨firstSet, firstPartition⟩
  rcases second with ⟨secondSet, secondPartition⟩
  have sets : firstSet = secondSet := congrArg Prod.fst same
  cases sets
  have partitions : firstPartition = secondPartition := Subtype.ext (congrArg Prod.snd same)
  cases partitions
  rfl

theorem saturated_marked_saturated_partition {h : V} (data : MarkedSaturatedPartitionData V h) :
    markToSaturatedPartition (saturatedToMarkedPartition data) = data := by
  apply forget_saturated_partition_data_injective
  apply Prod.ext
  · exact Subtype.ext (saturated_marked_vertices_recover data)
  · rfl

noncomputable def markedSaturatedPartitionLabels (V : Type u) (h : V) :
    LabelIso (RootMarkedPointedPartition V h) (MarkedSaturatedPartitionData V h) where
  forward := markToSaturatedPartition
  backward := saturatedToMarkedPartition
  left_inverse := marked_saturated_marked_partition
  right_inverse := saturated_marked_saturated_partition

noncomputable def rootMarkedPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (RootMarkedPointedPartition V h) :=
  sigmaListing (pointedPartitionListing vertices h) (fun partition =>
    predicateListing (partitionRootListing vertices partition).elements
      (partitionRootListing vertices partition).complete)

noncomputable def markedSaturatedPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (MarkedSaturatedPartitionData V h) :=
  sigmaListing (subtypeListing (predicateListing vertices.elements vertices.complete) (fun selected => ¬ selected h))
    (fun selected => subtypeListing (pointedPartitionListing vertices h)
      (fun partition => ∀ v, selected.val (partition.owner v) ↔ selected.val v))

theorem root_marked_saturated_partition_sum (vertices : FiniteListing V) (h : V)
    (weight : RootMarkedPointedPartition V h → Int) :
    ((rootMarkedPartitionListing vertices h).elements.map weight).sum =
      ((markedSaturatedPartitionListing vertices h).elements.map
        (fun data => weight (saturatedToMarkedPartition data))).sum :=
  weighted_sum_relabel_integer _ _ (markedSaturatedPartitionLabels V h) weight
    (fun data => weight (saturatedToMarkedPartition data))
    (fun data => congrArg weight (marked_saturated_marked_partition data).symm)

end ReducibleFlow.Formal


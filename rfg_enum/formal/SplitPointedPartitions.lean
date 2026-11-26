module
public import OrdinaryPointedOwners

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev SaturatedPointedPartition (V : Type u) (h : V) (selected : V → Prop) :=
  {partition : PointedPartition V h // ∀ v, selected (partition.owner v) ↔ selected v}

abbrev SplitPointedPartitionData (V : Type u) (h : V) (selected : V → Prop) (outside : ¬ selected h) :=
  PointedPartition (Option {v : V // selected v}) none ×
    PointedPartition {v : V // ¬ selected v} ⟨h, outside⟩

noncomputable def joinSplitPointedOwner {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (v : V) : V :=
  if member : selected v then (ordinaryPointedOwner data.fst ⟨v, member⟩).val
  else (data.snd.owner ⟨v, member⟩).val

theorem join_split_pointed_owner_selected {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (v : {v : V // selected v}) :
    joinSplitPointedOwner data v.val = (ordinaryPointedOwner data.fst v).val := by
  simp only [joinSplitPointedOwner, dif_pos v.property]

theorem join_split_pointed_owner_complement {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (v : {v : V // ¬ selected v}) :
    joinSplitPointedOwner data v.val = (data.snd.owner v).val := by
  simp only [joinSplitPointedOwner, dif_neg v.property]

noncomputable def joinSplitPointedPartition {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) : PointedPartition V h where
  owner := joinSplitPointedOwner data
  root := (join_split_pointed_owner_complement data ⟨h, outside⟩).trans
    (congrArg Subtype.val data.snd.root)
  noRoot := by
    intro v different same
    by_cases member : selected v
    · rw [join_split_pointed_owner_selected data ⟨v, member⟩] at same
      exact outside (same ▸ (ordinaryPointedOwner data.fst ⟨v, member⟩).property)
    · rw [join_split_pointed_owner_complement data ⟨v, member⟩] at same
      exact data.snd.noRoot ⟨v, member⟩
        (fun root => different (congrArg Subtype.val root)) (Subtype.ext same)
  idempotent := by
    intro v
    by_cases member : selected v
    · rw [join_split_pointed_owner_selected data ⟨v, member⟩,
        join_split_pointed_owner_selected data (ordinaryPointedOwner data.fst ⟨v, member⟩)]
      exact congrArg Subtype.val (ordinary_pointed_owner_idempotent data.fst ⟨v, member⟩)
    · rw [join_split_pointed_owner_complement data ⟨v, member⟩,
        join_split_pointed_owner_complement data (data.snd.owner ⟨v, member⟩)]
      exact congrArg Subtype.val (data.snd.idempotent ⟨v, member⟩)

theorem join_split_pointed_partition_saturated {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (v : V) :
    selected ((joinSplitPointedPartition data).owner v) ↔ selected v := by
  by_cases member : selected v
  · have owned : selected ((joinSplitPointedPartition data).owner v) := by
      change selected (joinSplitPointedOwner data v)
      rw [join_split_pointed_owner_selected data ⟨v, member⟩]
      exact (ordinaryPointedOwner data.fst ⟨v, member⟩).property
    exact ⟨fun _ => member, fun _ => owned⟩
  · have owned : ¬ selected ((joinSplitPointedPartition data).owner v) := by
      change ¬ selected (joinSplitPointedOwner data v)
      rw [join_split_pointed_owner_complement data ⟨v, member⟩]
      exact (data.snd.owner ⟨v, member⟩).property
    exact ⟨fun h => False.elim (owned h), fun h => False.elim (member h)⟩

noncomputable def joinSplitSaturatedPartition {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) : SaturatedPointedPartition V h selected :=
  ⟨joinSplitPointedPartition data, join_split_pointed_partition_saturated data⟩

def selectedPointedOwner {h : V} {selected : V → Prop}
    (partition : SaturatedPointedPartition V h selected) (v : {v : V // selected v}) : {v : V // selected v} :=
  ⟨partition.val.owner v.val, (partition.property v.val).mpr v.property⟩

theorem selected_pointed_owner_idempotent {h : V} {selected : V → Prop}
    (partition : SaturatedPointedPartition V h selected) (v : {v : V // selected v}) :
    selectedPointedOwner partition (selectedPointedOwner partition v) = selectedPointedOwner partition v :=
  Subtype.ext (partition.val.idempotent v.val)

def selectedPointedPartition {h : V} {selected : V → Prop}
    (partition : SaturatedPointedPartition V h selected) : PointedPartition (Option {v : V // selected v}) none :=
  liftOrdinaryPointedOwner (selectedPointedOwner partition) (selected_pointed_owner_idempotent partition)

def complementPointedPartition {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (partition : SaturatedPointedPartition V h selected) : PointedPartition {v : V // ¬ selected v} ⟨h, outside⟩ where
  owner v := ⟨partition.val.owner v.val, fun member => v.property ((partition.property v.val).mp member)⟩
  root := Subtype.ext partition.val.root
  noRoot := by
    intro v different same
    exact partition.val.noRoot v.val (fun root => different (Subtype.ext root)) (congrArg Subtype.val same)
  idempotent := fun v => Subtype.ext (partition.val.idempotent v.val)

def splitSaturatedPointedPartition {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (partition : SaturatedPointedPartition V h selected) : SplitPointedPartitionData V h selected outside :=
  (selectedPointedPartition partition, complementPointedPartition outside partition)

theorem join_split_saturated_pointed_partition {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (partition : SaturatedPointedPartition V h selected) :
    joinSplitSaturatedPartition (splitSaturatedPointedPartition outside partition) = partition := by
  apply Subtype.ext
  apply pointed_partition_ext
  funext v
  change joinSplitPointedOwner (splitSaturatedPointedPartition outside partition) v = partition.val.owner v
  by_cases member : selected v
  · rw [join_split_pointed_owner_selected _ ⟨v, member⟩]
    change (ordinaryPointedOwner (selectedPointedPartition partition) ⟨v, member⟩).val = _
    rw [selectedPointedPartition, ordinary_pointed_owner_lift]
    rfl
  · rw [join_split_pointed_owner_complement _ ⟨v, member⟩]
    rfl

theorem split_join_saturated_pointed_partition {h : V} {selected : V → Prop} (outside : ¬ selected h)
    (data : SplitPointedPartitionData V h selected outside) :
    splitSaturatedPointedPartition outside (joinSplitSaturatedPartition data) = data := by
  apply Prod.ext
  · apply ordinary_pointed_owner_ext
    intro v
    change ordinaryPointedOwner (selectedPointedPartition (joinSplitSaturatedPartition data)) v =
      ordinaryPointedOwner data.fst v
    rw [selectedPointedPartition, ordinary_pointed_owner_lift]
    apply Subtype.ext
    exact join_split_pointed_owner_selected data v
  · apply pointed_partition_ext
    funext v
    apply Subtype.ext
    exact join_split_pointed_owner_complement data v

noncomputable def saturatedPointedPartitionLabels {h : V} {selected : V → Prop} (outside : ¬ selected h) :
    LabelIso (SaturatedPointedPartition V h selected) (SplitPointedPartitionData V h selected outside) where
  forward := splitSaturatedPointedPartition outside
  backward := joinSplitSaturatedPartition
  left_inverse := join_split_saturated_pointed_partition outside
  right_inverse := split_join_saturated_pointed_partition outside

end ReducibleFlow.Formal


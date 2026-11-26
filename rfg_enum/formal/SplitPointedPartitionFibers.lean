module
public import SplitPointedPartitions
public import SumCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def optionNonrootValue (value : Option V) (different : value ≠ none) : V := by
  cases value with
  | none => exact False.elim (different rfl)
  | some v => exact v

theorem option_nonroot_value_some (value : Option V) (different : value ≠ none) :
    value = some (optionNonrootValue value different) := by
  cases value with
  | none => exact False.elim (different rfl)
  | some v => rfl

theorem ordinary_partition_root_owner (partition : PointedPartition (Option V) none)
    (root : PartitionRoot partition) :
    ordinaryPointedOwner partition (optionNonrootValue root.val root.property.1) =
      optionNonrootValue root.val root.property.1 := by
  have same := root.property.2
  rw [option_nonroot_value_some root.val root.property.1, ordinary_pointed_owner_some] at same
  exact Option.some.inj same

noncomputable def splitJoinedLeftRoot {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.fst) :
    PartitionRoot (joinSplitPointedPartition data) :=
  let label := optionNonrootValue root.val root.property.1
  ⟨label.val, fun same => outside (same ▸ label.property),
    (join_split_pointed_owner_selected data label).trans
      (congrArg Subtype.val (ordinary_partition_root_owner data.fst root))⟩

noncomputable def splitJoinedRightRoot {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.snd) :
    PartitionRoot (joinSplitPointedPartition data) :=
  ⟨root.val.val, fun same => root.property.1 (Subtype.ext same),
    (join_split_pointed_owner_complement data root.val).trans (congrArg Subtype.val root.property.2)⟩

noncomputable def splitJoinRootFromSum {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) :
    Sum (PartitionRoot data.fst) (PartitionRoot data.snd) → PartitionRoot (joinSplitPointedPartition data)
  | .inl root => splitJoinedLeftRoot data root
  | .inr root => splitJoinedRightRoot data root

noncomputable def splitJoinRootToSum {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (root : PartitionRoot (joinSplitPointedPartition data)) :
    Sum (PartitionRoot data.fst) (PartitionRoot data.snd) :=
  if member : selected root.val then
    .inl ⟨some ⟨root.val, member⟩, by simp,
      (ordinary_pointed_owner_some data.fst ⟨root.val, member⟩).trans
        (congrArg some (Subtype.ext
          ((join_split_pointed_owner_selected data ⟨root.val, member⟩).symm.trans root.property.2)))⟩
  else
    .inr ⟨⟨root.val, member⟩, fun same => root.property.1 (congrArg Subtype.val same),
      Subtype.ext ((join_split_pointed_owner_complement data ⟨root.val, member⟩).symm.trans root.property.2)⟩

theorem split_joined_roots_sum_roots {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (root : PartitionRoot (joinSplitPointedPartition data)) :
    splitJoinRootFromSum data (splitJoinRootToSum data root) = root := by
  unfold splitJoinRootToSum
  split
  · apply Subtype.ext
    rfl
  · apply Subtype.ext
    rfl

theorem split_sum_joined_roots_sum {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside)
    (root : Sum (PartitionRoot data.fst) (PartitionRoot data.snd)) :
    splitJoinRootToSum data (splitJoinRootFromSum data root) = root := by
  cases root with
  | inl root =>
    change splitJoinRootToSum data (splitJoinedLeftRoot data root) = Sum.inl root
    unfold splitJoinRootToSum
    split
    · apply congrArg Sum.inl
      apply Subtype.ext
      exact (option_nonroot_value_some root.val root.property.1).symm
    · rename_i absent
      exact False.elim (absent (optionNonrootValue root.val root.property.1).property)
  | inr root =>
    change splitJoinRootToSum data (splitJoinedRightRoot data root) = Sum.inr root
    unfold splitJoinRootToSum
    split
    · rename_i member
      exact False.elim (root.val.property member)
    · apply congrArg Sum.inr
      exact Subtype.ext (Subtype.ext rfl)

noncomputable def splitJoinedRootLabels {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) :
    LabelIso (Sum (PartitionRoot data.fst) (PartitionRoot data.snd))
      (PartitionRoot (joinSplitPointedPartition data)) where
  forward := splitJoinRootFromSum data
  backward := splitJoinRootToSum data
  left_inverse := split_sum_joined_roots_sum data
  right_inverse := split_joined_roots_sum_roots data

noncomputable def splitSelectedListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing {v : V // selected v} := subtypeListing vertices selected

noncomputable def splitComplementListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing {v : V // ¬ selected v} := subtypeListing vertices _

theorem split_joined_partition_root_count {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (vertices : FiniteListing V) (data : SplitPointedPartitionData V h selected outside) :
    partitionBlockCount vertices (joinSplitPointedPartition data) =
      partitionBlockCount (optionListing (splitSelectedListing vertices selected)) data.fst +
        partitionBlockCount (splitComplementListing vertices selected) data.snd := by
  let left := partitionRootListing (optionListing (splitSelectedListing vertices selected)) data.fst
  let right := partitionRootListing (splitComplementListing vertices selected) data.snd
  have count := cardinality_bijection ⟨partitionRootListing vertices (joinSplitPointedPartition data)⟩
    ⟨sumListing left right⟩ (splitJoinRootToSum data) (splitJoinRootFromSum data)
      (split_joined_roots_sum_roots data) (split_sum_joined_roots_sum data)
  rw [cardinality_sum ⟨left⟩ ⟨right⟩ _,
    cardinality_from_listing _ (partitionRootListing vertices (joinSplitPointedPartition data)),
    cardinality_from_listing _ left, cardinality_from_listing _ right] at count
  exact count

theorem split_joined_left_fiber_selected {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.fst)
    (vertex : PartitionFiber (joinSplitPointedPartition data) (splitJoinedLeftRoot data root)) :
    selected vertex.val := by
  apply (join_split_pointed_partition_saturated data vertex.val).mp
  rw [vertex.property]
  exact (optionNonrootValue root.val root.property.1).property

noncomputable def splitJoinedLeftFiberLabels {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.fst) :
    LabelIso (PartitionFiber (joinSplitPointedPartition data) (splitJoinedLeftRoot data root))
      (PartitionFiber data.fst root) where
  forward := fun vertex =>
    let label : {v : V // selected v} := ⟨vertex.val, split_joined_left_fiber_selected data root vertex⟩
    ⟨some label, (ordinary_pointed_owner_some data.fst label).trans
      ((congrArg some (Subtype.ext
        ((join_split_pointed_owner_selected data label).symm.trans vertex.property))).trans
          (option_nonroot_value_some root.val root.property.1).symm)⟩
  backward := fun vertex =>
    let label := optionNonrootValue vertex.val (partition_fiber_ne_root data.fst root vertex)
    ⟨label.val, (join_split_pointed_owner_selected data label).trans (congrArg Subtype.val (by
      apply Option.some.inj
      exact (ordinary_pointed_owner_some data.fst label).symm.trans
        (((congrArg data.fst.owner (option_nonroot_value_some vertex.val
          (partition_fiber_ne_root data.fst root vertex))).symm.trans vertex.property).trans
            (option_nonroot_value_some root.val root.property.1))))⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun vertex => Subtype.ext
    (option_nonroot_value_some vertex.val (partition_fiber_ne_root data.fst root vertex)).symm

theorem split_joined_right_fiber_complement {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.snd)
    (vertex : PartitionFiber (joinSplitPointedPartition data) (splitJoinedRightRoot data root)) :
    ¬ selected vertex.val := by
  intro member
  have ownerMember := (join_split_pointed_partition_saturated data vertex.val).mpr member
  rw [vertex.property] at ownerMember
  exact root.val.property ownerMember

noncomputable def splitJoinedRightFiberLabels {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.snd) :
    LabelIso (PartitionFiber (joinSplitPointedPartition data) (splitJoinedRightRoot data root))
      (PartitionFiber data.snd root) where
  forward := fun vertex =>
    ⟨⟨vertex.val, split_joined_right_fiber_complement data root vertex⟩,
      Subtype.ext ((join_split_pointed_owner_complement data
        ⟨vertex.val, split_joined_right_fiber_complement data root vertex⟩).symm.trans vertex.property)⟩
  backward := fun vertex =>
    ⟨vertex.val.val, (join_split_pointed_owner_complement data vertex.val).trans
      (congrArg Subtype.val vertex.property)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem split_joined_left_fiber_root {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.fst) :
    (splitJoinedLeftFiberLabels data root).forward
      (partitionFiberRoot (joinSplitPointedPartition data) (splitJoinedLeftRoot data root)) =
        partitionFiberRoot data.fst root :=
  Subtype.ext (option_nonroot_value_some root.val root.property.1).symm

theorem split_joined_right_fiber_root {h : V} {selected : V → Prop} {outside : ¬ selected h}
    (data : SplitPointedPartitionData V h selected outside) (root : PartitionRoot data.snd) :
    (splitJoinedRightFiberLabels data root).forward
      (partitionFiberRoot (joinSplitPointedPartition data) (splitJoinedRightRoot data root)) =
        partitionFiberRoot data.snd root := Subtype.ext (Subtype.ext rfl)

end ReducibleFlow.Formal


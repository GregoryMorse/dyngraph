module
public import AnchoredPartition
public import SumCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def joinedAnchorRoot {h a : V} (data : AnchorPartitionData V h a) :
    PartitionRoot (joinAnchorPartition data) :=
  ⟨data.snd.fst.val,
    fun same => data.fst.property.1 ((congrArg data.fst.val same).mp data.snd.fst.property),
    join_anchor_owner_member data _ data.snd.fst.property⟩

def joinedComplementRoot {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot data.snd.snd) : PartitionRoot (joinAnchorPartition data) :=
  ⟨c.val.val, fun same => c.property.1 (Subtype.ext same),
    (join_anchor_owner_complement data c.val).trans (congrArg Subtype.val c.property.2)⟩

def joinRootFromSum {h a : V} (data : AnchorPartitionData V h a) :
    Sum Unit (PartitionRoot data.snd.snd) → PartitionRoot (joinAnchorPartition data)
  | .inl _ => joinedAnchorRoot data
  | .inr c => joinedComplementRoot data c

theorem joined_root_selected {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot (joinAnchorPartition data)) (member : data.fst.val c.val) :
    c = joinedAnchorRoot data :=
  Subtype.ext (c.property.2.symm.trans (join_anchor_owner_member data c.val member))

noncomputable def joinRootToSum {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot (joinAnchorPartition data)) : Sum Unit (PartitionRoot data.snd.snd) := by
  classical
  exact if member : data.fst.val c.val then .inl () else
    .inr ⟨⟨c.val, member⟩, fun same => c.property.1 (congrArg Subtype.val same),
      Subtype.ext ((join_anchor_owner_complement data ⟨c.val, member⟩).symm.trans c.property.2)⟩

theorem joined_roots_sum_roots {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot (joinAnchorPartition data)) :
    joinRootFromSum data (joinRootToSum data c) = c := by
  classical
  unfold joinRootToSum
  split
  · exact (joined_root_selected data c (by assumption)).symm
  · apply Subtype.ext
    rfl

theorem sum_joined_roots_sum {h a : V} (data : AnchorPartitionData V h a)
    (value : Sum Unit (PartitionRoot data.snd.snd)) :
    joinRootToSum data (joinRootFromSum data value) = value := by
  classical
  cases value with
  | inl value =>
    cases value
    change joinRootToSum data (joinedAnchorRoot data) = Sum.inl ()
    unfold joinRootToSum
    split
    · rfl
    · rename_i absent
      exact False.elim (absent data.snd.fst.property)
  | inr c =>
    change joinRootToSum data (joinedComplementRoot data c) = Sum.inr c
    unfold joinRootToSum
    split
    · rename_i member
      exact False.elim (c.val.property member)
    · apply congrArg Sum.inr
      exact Subtype.ext (Subtype.ext rfl)

noncomputable def joinedRootLabels {h a : V} (data : AnchorPartitionData V h a) :
    LabelIso (Sum Unit (PartitionRoot data.snd.snd)) (PartitionRoot (joinAnchorPartition data)) where
  forward := joinRootFromSum data
  backward := joinRootToSum data
  left_inverse := sum_joined_roots_sum data
  right_inverse := joined_roots_sum_roots data

noncomputable def complementListing {h a : V} (listing : FiniteListing V)
    (block : AnchoredBlock V h a) : FiniteListing (ComplementLabel block) := subtypeListing listing _

noncomputable def blockListing {h a : V} (listing : FiniteListing V)
    (block : AnchoredBlock V h a) : FiniteListing (BlockLabel block) := subtypeListing listing _

theorem joined_partition_root_count {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) :
    (partitionRootListing listing (joinAnchorPartition data)).elements.length =
      1 + (partitionRootListing (complementListing listing data.fst) data.snd.snd).elements.length := by
  let rest := partitionRootListing (complementListing listing data.fst) data.snd.snd
  have count := cardinality_bijection ⟨partitionRootListing listing (joinAnchorPartition data)⟩
    ⟨sumListing unitListing rest⟩ (joinRootToSum data) (joinRootFromSum data)
      (joined_roots_sum_roots data) (sum_joined_roots_sum data)
  rw [cardinality_sum ⟨unitListing⟩ ⟨rest⟩ _] at count
  rw [cardinality_from_listing _ (partitionRootListing listing (joinAnchorPartition data)),
    cardinality_from_listing _ unitListing, cardinality_from_listing _ rest] at count
  exact count

def joinedAnchorFiberLabels {h a : V} (data : AnchorPartitionData V h a) :
    LabelIso (PartitionFiber (joinAnchorPartition data) (joinedAnchorRoot data)) (BlockLabel data.fst) where
  forward := fun v => ⟨v.val, (join_anchor_fiber_iff data v.val).mp
    (v.property.trans (join_anchor_owner_at_anchor data).symm)⟩
  backward := fun v => ⟨v.val, join_anchor_owner_member data v.val v.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem joined_complement_fiber_outside {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot data.snd.snd)
    (v : PartitionFiber (joinAnchorPartition data) (joinedComplementRoot data c)) : ¬ data.fst.val v.val := by
  intro member
  have rootEq : data.snd.fst.val = c.val.val :=
    (join_anchor_owner_member data v.val member).symm.trans v.property
  exact c.val.property ((congrArg data.fst.val rootEq).mp data.snd.fst.property)

def joinedComplementFiberLabels {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot data.snd.snd) :
    LabelIso (PartitionFiber (joinAnchorPartition data) (joinedComplementRoot data c))
      (PartitionFiber data.snd.snd c) where
  forward := fun v =>
    ⟨⟨v.val, joined_complement_fiber_outside data c v⟩,
      Subtype.ext ((join_anchor_owner_complement data
        ⟨v.val, joined_complement_fiber_outside data c v⟩).symm.trans v.property)⟩
  backward := fun v =>
    ⟨v.val.val, (join_anchor_owner_complement data v.val).trans (congrArg Subtype.val v.property)⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem joined_anchor_fiber_root {h a : V} (data : AnchorPartitionData V h a) :
    (joinedAnchorFiberLabels data).forward
      (partitionFiberRoot (joinAnchorPartition data) (joinedAnchorRoot data)) = data.snd.fst :=
  Subtype.ext rfl

theorem joined_complement_fiber_root {h a : V} (data : AnchorPartitionData V h a)
    (c : PartitionRoot data.snd.snd) :
    (joinedComplementFiberLabels data c).forward
      (partitionFiberRoot (joinAnchorPartition data) (joinedComplementRoot data c)) =
        partitionFiberRoot data.snd.snd c := Subtype.ext (Subtype.ext rfl)

theorem joined_anchor_cone_count {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) :
    finiteCardinality ⟨rootedConeDataListing
      (partitionFiberListing listing (joinAnchorPartition data) (joinedAnchorRoot data))
      (partitionFiberRoot (joinAnchorPartition data) (joinedAnchorRoot data))⟩ =
        finiteCardinality ⟨rootedConeDataListing (blockListing listing data.fst) data.snd.fst⟩ :=
  rooted_cone_count_relabel
    (partitionFiberListing listing (joinAnchorPartition data) (joinedAnchorRoot data))
    (blockListing listing data.fst) (joinedAnchorFiberLabels data) (joined_anchor_fiber_root data)

theorem joined_complement_cone_count {h a : V} (listing : FiniteListing V)
    (data : AnchorPartitionData V h a) (c : PartitionRoot data.snd.snd) :
    finiteCardinality ⟨rootedConeDataListing
      (partitionFiberListing listing (joinAnchorPartition data) (joinedComplementRoot data c))
      (partitionFiberRoot (joinAnchorPartition data) (joinedComplementRoot data c))⟩ =
        finiteCardinality ⟨rootedConeDataListing
          (partitionFiberListing (complementListing listing data.fst) data.snd.snd c)
          (partitionFiberRoot data.snd.snd c)⟩ :=
  rooted_cone_count_relabel
    (partitionFiberListing listing (joinAnchorPartition data) (joinedComplementRoot data c))
    (partitionFiberListing (complementListing listing data.fst) data.snd.snd c)
    (joinedComplementFiberLabels data c) (joined_complement_fiber_root data c)

end ReducibleFlow.Formal


module
public import RootedHeaderPartitionSplit
public import SplitPointedPartitionFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def joinedRootedOutsideHeader {h : V} (data : RootedHeaderSplitPartition V h)
    (c : PartitionRoot data.snd) : RootedHeader (joinRootedHeaderPartition data) :=
  let v := optionNonrootValue c.val c.property.1
  ⟨v.val, (joined_rooted_header_owner_outside data v).trans
    (congrArg Subtype.val (ordinary_partition_root_owner data.snd c))⟩

theorem joined_rooted_outside_header_not_root {h : V} (data : RootedHeaderSplitPartition V h)
    (c : PartitionRoot data.snd) : (joinedRootedOutsideHeader data c).val ≠ h := by
  intro same
  exact (optionNonrootValue c.val c.property.1).property (same.symm ▸ data.fst.property)

noncomputable def joinedRootedHeaderFromSum {h : V} (data : RootedHeaderSplitPartition V h) :
    Sum Unit (PartitionRoot data.snd) → RootedHeader (joinRootedHeaderPartition data)
  | .inl _ => rootedHeaderRoot (joinRootedHeaderPartition data)
  | .inr c => joinedRootedOutsideHeader data c

theorem joined_rooted_nonroot_header_outside {h : V} (data : RootedHeaderSplitPartition V h)
    (c : RootedHeader (joinRootedHeaderPartition data)) (different : c.val ≠ h) : ¬ data.fst.val c.val := by
  intro member
  exact different (c.property.symm.trans ((joined_rooted_header_root_fiber data c.val).mpr member))

noncomputable def joinedRootedHeaderToSum {h : V} (data : RootedHeaderSplitPartition V h)
    (c : RootedHeader (joinRootedHeaderPartition data)) : Sum Unit (PartitionRoot data.snd) :=
  if same : c.val = h then .inl () else
    let v : AnchorSetoidComplement data.fst := ⟨c.val, joined_rooted_nonroot_header_outside data c same⟩
    .inr ⟨some v, by simp, (ordinary_pointed_owner_some data.snd v).trans
      (congrArg some (Subtype.ext ((joined_rooted_header_owner_outside data v).symm.trans c.property)))⟩

theorem joined_rooted_sum_header_sum {h : V} (data : RootedHeaderSplitPartition V h)
    (c : Sum Unit (PartitionRoot data.snd)) :
    joinedRootedHeaderToSum data (joinedRootedHeaderFromSum data c) = c := by
  cases c with
  | inl tag =>
    cases tag
    change joinedRootedHeaderToSum data (rootedHeaderRoot (joinRootedHeaderPartition data)) = Sum.inl ()
    unfold joinedRootedHeaderToSum
    rw [dif_pos (show (rootedHeaderRoot (joinRootedHeaderPartition data)).val = h from rfl)]
  | inr c =>
    change joinedRootedHeaderToSum data (joinedRootedOutsideHeader data c) = Sum.inr c
    unfold joinedRootedHeaderToSum
    rw [dif_neg (joined_rooted_outside_header_not_root data c)]
    apply congrArg Sum.inr
    apply Subtype.ext
    exact (option_nonroot_value_some c.val c.property.1).symm

theorem joined_rooted_header_sum_header {h : V} (data : RootedHeaderSplitPartition V h)
    (c : RootedHeader (joinRootedHeaderPartition data)) :
    joinedRootedHeaderFromSum data (joinedRootedHeaderToSum data c) = c := by
  unfold joinedRootedHeaderToSum
  split
  · rename_i same
    exact Subtype.ext same.symm
  · exact Subtype.ext rfl

noncomputable def joinedRootedHeaderLabels {h : V} (data : RootedHeaderSplitPartition V h) :
    LabelIso (Sum Unit (PartitionRoot data.snd)) (RootedHeader (joinRootedHeaderPartition data)) where
  forward := joinedRootedHeaderFromSum data
  backward := joinedRootedHeaderToSum data
  left_inverse := joined_rooted_sum_header_sum data
  right_inverse := joined_rooted_header_sum_header data

noncomputable def joinedRootedRootFiberLabels {h : V} (data : RootedHeaderSplitPartition V h) :
    LabelIso (RootedHeaderFiber (joinRootedHeaderPartition data) (rootedHeaderRoot (joinRootedHeaderPartition data)))
      {v : V // data.fst.val v} where
  forward v := ⟨v.val, (joined_rooted_header_root_fiber data v.val).mp v.property⟩
  backward v := ⟨v.val, (joined_rooted_header_root_fiber data v.val).mpr v.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem joined_rooted_root_fiber_root {h : V} (data : RootedHeaderSplitPartition V h) :
    (joinedRootedRootFiberLabels data).forward
      (rootedHeaderFiberRoot (joinRootedHeaderPartition data) (rootedHeaderRoot (joinRootedHeaderPartition data))) =
        ⟨h, data.fst.property⟩ := Subtype.ext rfl

theorem joined_rooted_outside_fiber_outside {h : V} (data : RootedHeaderSplitPartition V h)
    (c : PartitionRoot data.snd) (v : RootedHeaderFiber (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c)) :
    ¬ data.fst.val v.val := by
  intro member
  have root : (joinRootedHeaderPartition data).owner v.val = h :=
    (joined_rooted_header_root_fiber data v.val).mpr member
  exact joined_rooted_outside_header_not_root data c (v.property.symm.trans root)

noncomputable def joinedRootedOutsideFiberLabels {h : V} (data : RootedHeaderSplitPartition V h)
    (c : PartitionRoot data.snd) :
    LabelIso (RootedHeaderFiber (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c))
      (PartitionFiber data.snd c) where
  forward v :=
    let label : AnchorSetoidComplement data.fst := ⟨v.val, joined_rooted_outside_fiber_outside data c v⟩
    ⟨some label, (ordinary_pointed_owner_some data.snd label).trans
      ((congrArg some (Subtype.ext ((joined_rooted_header_owner_outside data label).symm.trans v.property))).trans
        (option_nonroot_value_some c.val c.property.1).symm)⟩
  backward v :=
    let label := optionNonrootValue v.val (partition_fiber_ne_root data.snd c v)
    ⟨label.val, (joined_rooted_header_owner_outside data label).trans (congrArg Subtype.val (by
      apply Option.some.inj
      exact (ordinary_pointed_owner_some data.snd label).symm.trans
        (((congrArg data.snd.owner (option_nonroot_value_some v.val
          (partition_fiber_ne_root data.snd c v))).symm.trans v.property).trans
            (option_nonroot_value_some c.val c.property.1))))⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse v := Subtype.ext (option_nonroot_value_some v.val (partition_fiber_ne_root data.snd c v)).symm

theorem joined_rooted_outside_fiber_root {h : V} (data : RootedHeaderSplitPartition V h)
    (c : PartitionRoot data.snd) :
    (joinedRootedOutsideFiberLabels data c).forward
      (rootedHeaderFiberRoot (joinRootedHeaderPartition data) (joinedRootedOutsideHeader data c)) =
        partitionFiberRoot data.snd c :=
  Subtype.ext (option_nonroot_value_some c.val c.property.1).symm

end ReducibleFlow.Formal


module
public import RootedHeaderAssemblyBijection
public import OrdinaryPointedOwners
public import UnrootedAnchorPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev RootedHeaderSplitPartition (V : Type u) (h : V) :=
  Sigma (fun block : UnrootedAnchorBlock V h => PointedPartition (Option (AnchorSetoidComplement block)) none)

noncomputable def joinedRootedHeaderOwner {h : V} (data : RootedHeaderSplitPartition V h) (v : V) : V :=
  if member : data.fst.val v then h else (ordinaryPointedOwner data.snd ⟨v, member⟩).val

theorem joined_rooted_header_owner_inside {h : V} (data : RootedHeaderSplitPartition V h)
    (v : V) (member : data.fst.val v) : joinedRootedHeaderOwner data v = h := by
  simp only [joinedRootedHeaderOwner, dif_pos member]

theorem joined_rooted_header_owner_outside {h : V} (data : RootedHeaderSplitPartition V h)
    (v : AnchorSetoidComplement data.fst) :
    joinedRootedHeaderOwner data v.val = (ordinaryPointedOwner data.snd v).val := by
  simp only [joinedRootedHeaderOwner, dif_neg v.property]

noncomputable def joinRootedHeaderPartition {h : V} (data : RootedHeaderSplitPartition V h) :
    RootedHeaderPartition V h where
  owner := joinedRootedHeaderOwner data
  root := joined_rooted_header_owner_inside data h data.fst.property
  idempotent := by
    intro v
    by_cases member : data.fst.val v
    · rw [joined_rooted_header_owner_inside data v member,
        joined_rooted_header_owner_inside data h data.fst.property]
    · rw [joined_rooted_header_owner_outside data ⟨v, member⟩,
        joined_rooted_header_owner_outside data (ordinaryPointedOwner data.snd ⟨v, member⟩)]
      exact congrArg Subtype.val (ordinary_pointed_owner_idempotent data.snd ⟨v, member⟩)

theorem joined_rooted_header_root_fiber {h : V} (data : RootedHeaderSplitPartition V h) (v : V) :
    (joinRootedHeaderPartition data).owner v = h ↔ data.fst.val v := by
  by_cases member : data.fst.val v
  · exact ⟨fun _ => member, fun _ => joined_rooted_header_owner_inside data v member⟩
  · constructor
    · intro same
      change joinedRootedHeaderOwner data v = h at same
      rw [joined_rooted_header_owner_outside data ⟨v, member⟩] at same
      exact False.elim ((ordinaryPointedOwner data.snd ⟨v, member⟩).property (same.symm ▸ data.fst.property))
    · exact fun impossible => False.elim (member impossible)

def rootedHeaderRootBlock {h : V} (partition : RootedHeaderPartition V h) : UnrootedAnchorBlock V h :=
  ⟨fun v => partition.owner v = h, partition.root⟩

def rootedHeaderOutsideOwner {h : V} (partition : RootedHeaderPartition V h)
    (v : AnchorSetoidComplement (rootedHeaderRootBlock partition)) :
    AnchorSetoidComplement (rootedHeaderRootBlock partition) :=
  ⟨partition.owner v.val, fun same => v.property ((partition.idempotent v.val).symm.trans same)⟩

theorem rooted_header_outside_owner_idempotent {h : V} (partition : RootedHeaderPartition V h)
    (v : AnchorSetoidComplement (rootedHeaderRootBlock partition)) :
    rootedHeaderOutsideOwner partition (rootedHeaderOutsideOwner partition v) = rootedHeaderOutsideOwner partition v :=
  Subtype.ext (partition.idempotent v.val)

def rootedHeaderOutsidePartition {h : V} (partition : RootedHeaderPartition V h) :
    PointedPartition (Option (AnchorSetoidComplement (rootedHeaderRootBlock partition))) none :=
  liftOrdinaryPointedOwner (rootedHeaderOutsideOwner partition) (rooted_header_outside_owner_idempotent partition)

def splitRootedHeaderPartition {h : V} (partition : RootedHeaderPartition V h) : RootedHeaderSplitPartition V h :=
  ⟨rootedHeaderRootBlock partition, rootedHeaderOutsidePartition partition⟩

theorem rooted_header_partition_join_split {h : V} (partition : RootedHeaderPartition V h) :
    joinRootedHeaderPartition (splitRootedHeaderPartition partition) = partition := by
  apply rooted_header_partition_ext
  funext v
  change joinedRootedHeaderOwner (splitRootedHeaderPartition partition) v = partition.owner v
  by_cases member : partition.owner v = h
  · exact (joined_rooted_header_owner_inside _ v member).trans member.symm
  · rw [joined_rooted_header_owner_outside _ ⟨v, member⟩]
    change (ordinaryPointedOwner (rootedHeaderOutsidePartition partition) ⟨v, member⟩).val = _
    rw [rootedHeaderOutsidePartition, ordinary_pointed_owner_lift]
    rfl

theorem rooted_header_partition_join_injective {h : V} (first second : RootedHeaderSplitPartition V h)
    (same : joinRootedHeaderPartition first = joinRootedHeaderPartition second) : first = second := by
  have blocks : first.fst = second.fst := by
    apply Subtype.ext
    funext v
    apply propext
    rw [← joined_rooted_header_root_fiber first v, ← joined_rooted_header_root_fiber second v, same]
  rcases first with ⟨firstBlock, firstRest⟩
  rcases second with ⟨secondBlock, secondRest⟩
  cases blocks
  have rests : firstRest = secondRest := by
    apply ordinary_pointed_owner_ext
    intro v
    apply Subtype.ext
    exact (joined_rooted_header_owner_outside ⟨firstBlock, firstRest⟩ v).symm.trans
      ((congrArg (fun partition => partition.owner v.val) same).trans
        (joined_rooted_header_owner_outside ⟨firstBlock, secondRest⟩ v))
  cases rests
  rfl

theorem rooted_header_partition_split_join {h : V} (data : RootedHeaderSplitPartition V h) :
    splitRootedHeaderPartition (joinRootedHeaderPartition data) = data :=
  rooted_header_partition_join_injective _ _ (rooted_header_partition_join_split _)

noncomputable def rootedHeaderSplitPartitionLabels (V : Type u) (h : V) :
    LabelIso (RootedHeaderPartition V h) (RootedHeaderSplitPartition V h) where
  forward := splitRootedHeaderPartition
  backward := joinRootedHeaderPartition
  left_inverse := rooted_header_partition_join_split
  right_inverse := rooted_header_partition_split_join

noncomputable def rootedHeaderSplitPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (RootedHeaderSplitPartition V h) :=
  sigmaListing (unrootedAnchorBlockListing vertices h)
    (fun block => pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none)

theorem rooted_header_partition_root_split_sum (vertices : FiniteListing V) (h : V)
    (weight : RootedHeaderPartition V h → Int) :
    ((rootedHeaderPartitionListing vertices h).elements.map weight).sum =
      ((unrootedAnchorBlockListing vertices h).elements.map (fun block =>
        ((pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none).elements.map
          (fun rest => weight (joinRootedHeaderPartition ⟨block, rest⟩))).sum)).sum := by
  have transported := weighted_sum_relabel_integer (rootedHeaderPartitionListing vertices h)
    (rootedHeaderSplitPartitionListing vertices h) (rootedHeaderSplitPartitionLabels V h)
    weight (fun data => weight (joinRootedHeaderPartition data))
    (fun partition => congrArg weight (rooted_header_partition_join_split partition).symm)
  exact transported.trans (weighted_sigma_sum_integer (unrootedAnchorBlockListing vertices h)
    (fun block => pointedPartitionListing (optionListing (subtypeListing vertices (fun v => ¬ block.val v))) none)
    (fun data => weight (joinRootedHeaderPartition data)))

end ReducibleFlow.Formal


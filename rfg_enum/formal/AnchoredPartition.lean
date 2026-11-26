module
public import ConeLayerBoundary

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The block containing the anchor, separated from the distinguished
external root. Blocks are subsets, not ordered lists or named indices. -/
def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}

abbrev BlockLabel {h a : V} (block : AnchoredBlock V h a) := {v // block.val v}
abbrev ComplementLabel {h a : V} (block : AnchoredBlock V h a) := {v // ¬ block.val v}

def complementRoot {h a : V} (block : AnchoredBlock V h a) : ComplementLabel block :=
  ⟨h, block.property.1⟩

/-- Choose the pointed anchor block and a partition of its complement.
The distinguished root remains outside every counted block. -/
def AnchorPartitionData (V : Type u) (h a : V) :=
  Sigma (fun block : AnchoredBlock V h a =>
    BlockLabel block × PointedPartition (ComplementLabel block) (complementRoot block))

noncomputable def joinAnchorOwner {h a : V} (data : AnchorPartitionData V h a) (v : V) : V := by
  classical
  exact if member : data.fst.val v then data.snd.fst.val
    else (data.snd.snd.owner ⟨v, member⟩).val

theorem join_anchor_owner_member {h a : V} (data : AnchorPartitionData V h a)
    (v : V) (member : data.fst.val v) : joinAnchorOwner data v = data.snd.fst.val := by
  classical
  simp only [joinAnchorOwner, dif_pos member]

theorem join_anchor_owner_complement {h a : V} (data : AnchorPartitionData V h a)
    (v : ComplementLabel data.fst) : joinAnchorOwner data v.val = (data.snd.snd.owner v).val := by
  classical
  simp only [joinAnchorOwner, dif_neg v.property]

noncomputable def joinAnchorPartition {h a : V} (data : AnchorPartitionData V h a) :
    PointedPartition V h where
  owner := joinAnchorOwner data
  root := (join_anchor_owner_complement data (complementRoot data.fst)).trans
    (congrArg Subtype.val data.snd.snd.root)
  noRoot := by
    intro v different
    classical
    by_cases member : data.fst.val v
    · rw [join_anchor_owner_member data v member]
      intro rootEq
      exact data.fst.property.1 ((congrArg data.fst.val rootEq).mp data.snd.fst.property)
    · rw [join_anchor_owner_complement data ⟨v, member⟩]
      intro rootEq
      exact data.snd.snd.noRoot ⟨v, member⟩
        (fun same => different (congrArg Subtype.val same)) (Subtype.ext rootEq)
  idempotent := by
    intro v
    classical
    by_cases member : data.fst.val v
    · rw [join_anchor_owner_member data v member,
        join_anchor_owner_member data data.snd.fst.val data.snd.fst.property]
    · rw [join_anchor_owner_complement data ⟨v, member⟩,
        join_anchor_owner_complement data (data.snd.snd.owner ⟨v, member⟩)]
      exact congrArg Subtype.val (data.snd.snd.idempotent ⟨v, member⟩)

theorem join_anchor_owner_at_anchor {h a : V} (data : AnchorPartitionData V h a) :
    (joinAnchorPartition data).owner a = data.snd.fst.val :=
  join_anchor_owner_member data a data.fst.property.2

theorem join_anchor_fiber_iff {h a : V} (data : AnchorPartitionData V h a) (v : V) :
    (joinAnchorPartition data).owner v = (joinAnchorPartition data).owner a ↔ data.fst.val v := by
  classical
  rw [join_anchor_owner_at_anchor]
  constructor
  · intro same
    by_cases member : data.fst.val v
    · exact member
    · change joinAnchorOwner data v = data.snd.fst.val at same
      rw [join_anchor_owner_complement data ⟨v, member⟩] at same
      exact False.elim ((data.snd.snd.owner ⟨v, member⟩).property (same ▸ data.snd.fst.property))
  · exact join_anchor_owner_member data v

def splitAnchorBlock {h a : V} (partition : PointedPartition V h) (different : a ≠ h) :
    AnchoredBlock V h a :=
  ⟨fun v => partition.owner v = partition.owner a,
    ⟨fun same => partition.noRoot a different (same.symm.trans partition.root), rfl⟩⟩

def splitAnchorRoot {h a : V} (partition : PointedPartition V h) (different : a ≠ h) :
    BlockLabel (splitAnchorBlock partition different) :=
  ⟨partition.owner a, partition.idempotent a⟩

def splitComplementOwner {h a : V} (partition : PointedPartition V h) (different : a ≠ h)
    (v : ComplementLabel (splitAnchorBlock partition different)) :
    ComplementLabel (splitAnchorBlock partition different) :=
  ⟨partition.owner v.val, fun wrong => v.property ((partition.idempotent v.val).symm.trans wrong)⟩

def splitComplementPartition {h a : V} (partition : PointedPartition V h) (different : a ≠ h) :
    PointedPartition (ComplementLabel (splitAnchorBlock partition different))
      (complementRoot (splitAnchorBlock partition different)) where
  owner := splitComplementOwner partition different
  root := Subtype.ext partition.root
  noRoot := fun v neRoot wrong => partition.noRoot v.val
    (fun same => neRoot (Subtype.ext same)) (congrArg Subtype.val wrong)
  idempotent := fun v => Subtype.ext (partition.idempotent v.val)

def splitAnchorPartition {h a : V} (partition : PointedPartition V h) (different : a ≠ h) :
    AnchorPartitionData V h a :=
  ⟨splitAnchorBlock partition different, splitAnchorRoot partition different,
    splitComplementPartition partition different⟩

theorem join_split_anchor_partition {h a : V} (partition : PointedPartition V h) (different : a ≠ h) :
    joinAnchorPartition (splitAnchorPartition partition different) = partition := by
  classical
  have owners : (joinAnchorPartition (splitAnchorPartition partition different)).owner = partition.owner := by
    funext v
    by_cases member : (splitAnchorBlock partition different).val v
    · exact (join_anchor_owner_member (splitAnchorPartition partition different) v member).trans member.symm
    · exact join_anchor_owner_complement (splitAnchorPartition partition different) ⟨v, member⟩
  exact pointed_partition_ext owners

theorem join_anchor_partition_injective {h a : V} (first second : AnchorPartitionData V h a)
    (same : joinAnchorPartition first = joinAnchorPartition second) : first = second := by
  have blocks : first.fst = second.fst := by
    apply Subtype.ext
    funext v
    apply propext
    rw [← join_anchor_fiber_iff first v, ← join_anchor_fiber_iff second v, same]
  obtain ⟨firstBlock, firstRoot, firstRest⟩ := first
  obtain ⟨secondBlock, secondRoot, secondRest⟩ := second
  cases blocks
  have roots : firstRoot = secondRoot := Subtype.ext
    ((join_anchor_owner_at_anchor ⟨firstBlock, firstRoot, firstRest⟩).symm.trans
      ((congrArg (fun partition : PointedPartition V h => partition.owner a) same).trans
        (join_anchor_owner_at_anchor ⟨firstBlock, secondRoot, secondRest⟩)))
  cases roots
  have owners : firstRest.owner = secondRest.owner := by
    funext v
    apply Subtype.ext
    exact (join_anchor_owner_complement ⟨firstBlock, firstRoot, firstRest⟩ v).symm.trans
      ((congrArg (fun partition : PointedPartition V h => partition.owner v.val) same).trans
        (join_anchor_owner_complement ⟨firstBlock, firstRoot, secondRest⟩ v))
  cases firstRest
  cases secondRest
  cases owners
  rfl

theorem split_join_anchor_partition {h a : V} (data : AnchorPartitionData V h a) (different : a ≠ h) :
    splitAnchorPartition (joinAnchorPartition data) different = data :=
  join_anchor_partition_injective _ _ (join_split_anchor_partition _ different)

end ReducibleFlow.Formal


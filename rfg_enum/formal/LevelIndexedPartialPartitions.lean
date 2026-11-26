module
public import LevelOrderedPointedSlots

@[expose] public section

/-! An order of the roots of an actual partial partition, and exact
reconstruction from independent disjoint ordered pointed blocks. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {c : Nat}

structure LevelIndexedPartialPartition (V : Type u) (h : V) (c : Nat) where
  partition : LevelPartialPartition V h
  roots : Fin c → V
  rootFixed : ∀ i, partition.owner (roots i) = some (roots i)
  distinct : ∀ i j, roots i = roots j → i = j
  complete : ∀ r, partition.owner r = some r → ∃ i, roots i = r

theorem level_indexed_partial_partition_ext {first second : LevelIndexedPartialPartition V h c}
    (partitions : first.partition = second.partition) (roots : first.roots = second.roots) : first = second := by
  cases first
  cases second
  cases partitions
  cases roots
  rfl

def levelIndexedPartialSlotLabels (data : LevelIndexedPartialPartition V h c) (i : Fin c) (v : V) : Prop :=
  data.partition.owner v = some (data.roots i)

theorem level_indexed_partial_slot_spec (data : LevelIndexedPartialPartition V h c) :
    LevelOrderedPointedSlotSpec h (levelIndexedPartialSlotLabels data) data.roots where
  rootMember := data.rootFixed
  entryExcluded := by
    intro i v member same
    change data.partition.owner v = some (data.roots i) at member
    rw [same, data.partition.entry] at member
    cases member
  disjoint := by
    intro i j different v first second
    exact different (data.distinct i j (Option.some.inj (first.symm.trans second)))

noncomputable def levelOrderedSlotsIndexedPartition (labels : Fin c → V → Prop) (roots : Fin c → V)
    (spec : LevelOrderedPointedSlotSpec h labels roots) : LevelIndexedPartialPartition V h c where
  partition := levelOrderedSlotPartition labels roots spec
  roots := roots
  rootFixed := fun i => level_ordered_slot_owner_member labels roots spec i (roots i) (spec.rootMember i)
  distinct := level_ordered_slot_root_injective labels roots spec
  complete := by
    intro r fixed
    obtain ⟨i, _, same⟩ := level_ordered_slot_owner_some labels roots r r fixed
    exact ⟨i, same⟩

theorem level_indexed_partial_partition_reconstructed (data : LevelIndexedPartialPartition V h c) :
    levelOrderedSlotPartition (levelIndexedPartialSlotLabels data) data.roots (level_indexed_partial_slot_spec data) =
      data.partition := by
  open Classical in
  apply level_partial_partition_ext
  funext v
  cases image : data.partition.owner v with
  | none =>
      have absent : ¬ ∃ i, levelIndexedPartialSlotLabels data i v := by
        rintro ⟨i, member⟩
        change data.partition.owner v = some (data.roots i) at member
        rw [image] at member
        cases member
      change levelOrderedSlotOwner (levelIndexedPartialSlotLabels data) data.roots v = none
      rw [levelOrderedSlotOwner, dite_eq_right absent]
  | some r =>
      have fixed := (data.partition.assigned v r image).2
      obtain ⟨i, same⟩ := data.complete r fixed
      have member : levelIndexedPartialSlotLabels data i v := by
        change data.partition.owner v = some (data.roots i)
        rw [same]
        exact image
      have owned := level_ordered_slot_owner_member (levelIndexedPartialSlotLabels data) data.roots
        (level_indexed_partial_slot_spec data) i v member
      rw [same] at owned
      exact owned

abbrev LevelOrderedPointedSlotData (V : Type u) (h : V) (c : Nat) :=
  {data : (Fin c → V → Prop) × (Fin c → V) // LevelOrderedPointedSlotSpec h data.1 data.2}

def levelIndexedPartialSplit (data : LevelIndexedPartialPartition V h c) : LevelOrderedPointedSlotData V h c :=
  ⟨(levelIndexedPartialSlotLabels data, data.roots), level_indexed_partial_slot_spec data⟩

noncomputable def levelIndexedPartialJoin (data : LevelOrderedPointedSlotData V h c) : LevelIndexedPartialPartition V h c :=
  levelOrderedSlotsIndexedPartition data.val.1 data.val.2 data.property

theorem level_indexed_partial_join_split (data : LevelIndexedPartialPartition V h c) :
    levelIndexedPartialJoin (levelIndexedPartialSplit data) = data :=
  level_indexed_partial_partition_ext (level_indexed_partial_partition_reconstructed data) rfl

theorem level_indexed_partial_split_join (data : LevelOrderedPointedSlotData V h c) :
    levelIndexedPartialSplit (levelIndexedPartialJoin data) = data := by
  apply Subtype.ext
  apply Prod.ext
  · funext i v
    exact propext (level_ordered_slot_partition_fiber_iff data.val.1 data.val.2 data.property i v)
  · rfl

end ReducibleFlow.Formal


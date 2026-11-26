module
public import LevelMarkedOrderedDecorationCounts

@[expose] public section

/-! Independent ordered pointed blocks on the original label carrier.
Their constraints concern only disjointness, entry exclusion and root
membership; no partition recovery or graph validity is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {c : Nat}

structure LevelOrderedPointedSlotSpec (h : V) (labels : Fin c → V → Prop) (roots : Fin c → V) : Prop where
  rootMember : ∀ i, labels i (roots i)
  entryExcluded : ∀ i v, labels i v → v ≠ h
  disjoint : ∀ i j, i ≠ j → ∀ v, labels i v → ¬ labels j v

open Classical

variable (labels : Fin c → V → Prop) (roots : Fin c → V) (spec : LevelOrderedPointedSlotSpec h labels roots)

include spec in
theorem level_ordered_slot_index_unique (i j : Fin c) (v : V) (first : labels i v) (second : labels j v) : i = j :=
  Classical.byContradiction (fun different => spec.disjoint i j different v first second)

include spec in
theorem level_ordered_slot_root_injective (i j : Fin c) (same : roots i = roots j) : i = j :=
  level_ordered_slot_index_unique labels roots spec i j (roots i) (spec.rootMember i) (same.symm ▸ spec.rootMember j)

include spec in
theorem level_ordered_slot_root_nonentry (i : Fin c) : roots i ≠ h :=
  spec.entryExcluded i (roots i) (spec.rootMember i)

noncomputable def levelOrderedSlotOwner (v : V) : Option V :=
  if member : ∃ i, labels i v then some (roots (Classical.choose member)) else none

include spec in
theorem level_ordered_slot_owner_member (i : Fin c) (v : V) (member : labels i v) :
    levelOrderedSlotOwner labels roots v = some (roots i) := by
  have witness : ∃ j, labels j v := ⟨i, member⟩
  rw [levelOrderedSlotOwner, dite_eq_left witness]
  have same := level_ordered_slot_index_unique labels roots spec (Classical.choose witness) i v
    (Classical.choose_spec witness) member
  rw [same]

theorem level_ordered_slot_owner_some (v r : V) (owned : levelOrderedSlotOwner labels roots v = some r) :
    ∃ i, labels i v ∧ roots i = r := by
  unfold levelOrderedSlotOwner at owned
  split at owned
  · rename_i member
    exact ⟨Classical.choose member, Classical.choose_spec member, Option.some.inj owned⟩
  · cases owned

include spec in
theorem level_ordered_slot_owner_entry : levelOrderedSlotOwner labels roots h = none := by
  have absent : ¬ ∃ i, labels i h := by
    rintro ⟨i, member⟩
    exact spec.entryExcluded i h member rfl
  rw [levelOrderedSlotOwner, dite_eq_right absent]

include spec in
noncomputable def levelOrderedSlotPartition : LevelPartialPartition V h where
  owner := levelOrderedSlotOwner labels roots
  entry := level_ordered_slot_owner_entry labels roots spec
  assigned := by
    intro v r owned
    obtain ⟨i, _, same⟩ := level_ordered_slot_owner_some labels roots v r owned
    subst r
    exact ⟨level_ordered_slot_root_nonentry labels roots spec i,
      level_ordered_slot_owner_member labels roots spec i (roots i) (spec.rootMember i)⟩

include spec in
theorem level_ordered_slot_partition_fiber_iff (i : Fin c) (v : V) :
    (levelOrderedSlotPartition labels roots spec).owner v = some (roots i) ↔ labels i v := by
  constructor
  · intro owned
    obtain ⟨j, member, same⟩ := level_ordered_slot_owner_some labels roots v (roots i) owned
    have equal := level_ordered_slot_root_injective labels roots spec j i same
    exact equal ▸ member
  · exact level_ordered_slot_owner_member labels roots spec i v

end ReducibleFlow.Formal


module
public import LevelMarkedIndexedDecorations

@[expose] public section

/-! Exact complete indexed partitions and original colored allocations,
with both inverse maps preserving owners, roots and mandatory coverage. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

abbrev LevelCompleteIndexedPartition (V : Type u) (h : V) (marks children : V → Prop) (ret : Option V) (c : Nat) :=
  {indexed : LevelIndexedPartialPartition V h c // (∀ i, ret ≠ some (indexed.roots i)) ∧
    ∀ v, marks v ∨ children v → indexed.partition.owner v ≠ none}

noncomputable def levelCompleteIndexedToPointed
    (indexed : LevelCompleteIndexedPartition V h marks children ret c) :
    LevelOrderedColoredPointedSlots V h marks children ret c := by
  refine ⟨levelIndexedPartialSplit indexed.val, indexed.property.1, ?_⟩
  intro v seed
  have assigned := indexed.property.2 v seed
  obtain ⟨root, owned⟩ := level_partial_owner_root_exists indexed.val.partition v assigned
  obtain ⟨i, same⟩ := indexed.val.complete root.val root.property
  refine ⟨i, ?_⟩
  change indexed.val.partition.owner v = some (indexed.val.roots i)
  rw [same]
  exact owned

noncomputable def levelCompletePointedToIndexed
    (pointed : LevelOrderedColoredPointedSlots V h marks children ret c) :
    LevelCompleteIndexedPartition V h marks children ret c := by
  refine ⟨levelIndexedPartialJoin pointed.val, pointed.property.1, ?_⟩
  intro v seed
  obtain ⟨i, member⟩ := pointed.property.2 v seed
  have owned := level_ordered_slot_owner_member pointed.val.val.1 pointed.val.val.2 pointed.val.property i v member
  change levelOrderedSlotOwner pointed.val.val.1 pointed.val.val.2 v ≠ none
  rw [owned]
  intro impossible
  cases impossible

theorem level_complete_indexed_pointed_indexed
    (indexed : LevelCompleteIndexedPartition V h marks children ret c) :
    levelCompletePointedToIndexed (levelCompleteIndexedToPointed indexed) = indexed :=
  Subtype.ext (level_indexed_partial_join_split indexed.val)

theorem level_complete_pointed_indexed_pointed
    (pointed : LevelOrderedColoredPointedSlots V h marks children ret c) :
    levelCompleteIndexedToPointed (levelCompletePointedToIndexed pointed) = pointed :=
  Subtype.ext (level_indexed_partial_split_join pointed.val)

noncomputable def levelCompleteIndexedAllocationLabels (colors : LevelSlotColorSpec h marks children ret) :
    LabelIso (LevelCompleteIndexedPartition V h marks children ret c) (LevelColoredSlotArray h marks children ret c) :=
  (⟨levelCompleteIndexedToPointed, levelCompletePointedToIndexed,
    level_complete_indexed_pointed_indexed, level_complete_pointed_indexed_pointed⟩ :
    LabelIso (LevelCompleteIndexedPartition V h marks children ret c) (LevelOrderedColoredPointedSlots V h marks children ret c)).trans
    ⟨levelOrderedColoredSlotsSplit colors, levelOrderedColoredSlotsJoin colors,
      level_ordered_colored_slots_join_split colors, level_ordered_colored_slots_split_join colors⟩

end ReducibleFlow.Formal


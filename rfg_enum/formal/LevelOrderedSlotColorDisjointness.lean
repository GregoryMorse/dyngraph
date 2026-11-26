module
public import LevelSlotPrefixNumericFactor

@[expose] public section

/-! Complete joined block disjointness is exactly disjoint original
color selections plus unique absorption of the literal return label. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def LevelOrderedSlotJoinedDisjoint (data : Fin c → LevelColoredSlotData h marks children ret) : Prop :=
  ∀ i j, i ≠ j → ∀ v, levelColoredSlotJoinedLabels (data i) v → ¬ levelColoredSlotJoinedLabels (data j) v

def LevelOrderedSlotColorDisjoint (data : Fin c → LevelColoredSlotData h marks children ret) : Prop :=
  (∀ i j, i ≠ j → ∀ v, (data i).markLabels v → ¬ (data j).markLabels v) ∧
  (∀ i j, i ≠ j → ∀ v, (data i).childLabels v → ¬ (data j).childLabels v) ∧
  (∀ i j, i ≠ j → ∀ v, (data i).fillerLabels v → ¬ (data j).fillerLabels v)

def LevelOrderedSlotReturnExclusive (data : Fin c → LevelColoredSlotData h marks children ret) : Prop :=
  ∀ i j, (data i).absorbed = true → (data j).absorbed = true → i = j

variable (colors : LevelSlotColorSpec h marks children ret) (data : Fin c → LevelColoredSlotData h marks children ret)

theorem level_ordered_slot_joined_color_disjoint (disjoint : LevelOrderedSlotJoinedDisjoint data) :
    LevelOrderedSlotColorDisjoint data := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j different v first second
    exact disjoint i j different v (Or.inl first) (Or.inl second)
  · intro i j different v first second
    exact disjoint i j different v (Or.inr (Or.inl first)) (Or.inr (Or.inl second))
  · intro i j different v first second
    exact disjoint i j different v (Or.inr (Or.inr (Or.inl first))) (Or.inr (Or.inr (Or.inl second)))

include colors in
theorem level_ordered_slot_joined_return_exclusive (disjoint : LevelOrderedSlotJoinedDisjoint data) :
    LevelOrderedSlotReturnExclusive data := by
  open Classical in
  intro i j first second
  apply Classical.byContradiction
  intro different
  have existsReturn := (level_slot_absorbed_return_flag_iff (levelColoredSlotJoinedLabels (data i)) ret).mp
    ((level_colored_slot_join_return_flag colors (data i)).trans first)
  obtain ⟨r, returned, member⟩ := existsReturn
  have other := (level_colored_slot_join_return colors (data j) r returned).mpr second
  exact disjoint i j different r member other

include colors in
theorem level_ordered_slot_color_return_joined_disjoint (disjoint : LevelOrderedSlotColorDisjoint data)
    (exclusive : LevelOrderedSlotReturnExclusive data) : LevelOrderedSlotJoinedDisjoint data := by
  intro i j different v first second
  rcases first with marked | child | filler | returned
  · have other := (level_colored_slot_join_marked colors (data j) v).mp ⟨second, (data i).markContained v marked⟩
    exact disjoint.1 i j different v marked other
  · have other := (level_colored_slot_join_child colors (data j) v).mp ⟨second, (data i).childContained v child⟩
    exact disjoint.2.1 i j different v child other
  · have other := (level_colored_slot_join_filler (data j) v).mp ⟨second, (data i).fillerContained v filler⟩
    exact disjoint.2.2 i j different v filler other
  · have other := (level_colored_slot_join_return colors (data j) v returned.2).mp second
    exact different (exclusive i j returned.1 other)

include colors in
theorem level_ordered_slot_joined_disjoint_iff :
    LevelOrderedSlotJoinedDisjoint data ↔ LevelOrderedSlotColorDisjoint data ∧ LevelOrderedSlotReturnExclusive data :=
  ⟨fun disjoint => ⟨level_ordered_slot_joined_color_disjoint data disjoint,
    level_ordered_slot_joined_return_exclusive colors data disjoint⟩,
    fun pair => level_ordered_slot_color_return_joined_disjoint colors data pair.1 pair.2⟩

end ReducibleFlow.Formal


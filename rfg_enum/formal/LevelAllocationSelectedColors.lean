module
public import LevelMarkedSignatureDecorationCounts
public import ColoredLabelIsomorphisms

@[expose] public section

/-! Literal selected colors and their unique original slot indices.
The entry and physical return are excluded by the original color fields. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

def LevelSlotChosenLabels (data : LevelColoredSlotData h marks children ret) (v : V) : Prop :=
  data.markLabels v ∨ data.childLabels v ∨ data.fillerLabels v

noncomputable def levelSlotSelectedColor (data : LevelColoredSlotData h marks children ret) (v : V) : LevelSlotRootColor :=
  if data.markLabels v then .mark else if data.childLabels v then .child else .filler

theorem level_slot_color_chosen (data : LevelColoredSlotData h marks children ret) (v : V) (color : LevelSlotRootColor)
    (selected : levelSlotRootPredicate color data.markLabels data.childLabels data.fillerLabels v) : LevelSlotChosenLabels data v := by
  cases color with
  | mark => exact Or.inl selected
  | child => exact Or.inr (Or.inl selected)
  | filler => exact Or.inr (Or.inr selected)

theorem level_slot_chosen_joined (data : LevelColoredSlotData h marks children ret) (v : V)
    (chosen : LevelSlotChosenLabels data v) : levelColoredSlotJoinedLabels data v := by
  rcases chosen with marked | child | filler
  · exact Or.inl marked
  · exact Or.inr (Or.inl child)
  · exact Or.inr (Or.inr (Or.inl filler))

theorem level_slot_chosen_nonentry (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelColoredSlotData h marks children ret) (v : V) (chosen : LevelSlotChosenLabels data v) : v ≠ h :=
  (levelColoredSlotJoin colors data).property.entryExcluded v (level_slot_chosen_joined data v chosen)

theorem level_slot_chosen_nonreturn (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelColoredSlotData h marks children ret) (v : V) (chosen : LevelSlotChosenLabels data v) : ret ≠ some v := by
  intro returned
  rcases chosen with marked | child | filler
  · exact (colors.properReturn v returned).2.1 (data.markContained v marked)
  · exact (colors.properReturn v returned).2.2 (data.childContained v child)
  · exact (data.fillerContained v filler).2.2.2 returned

theorem level_slot_selected_color_iff (colors : LevelSlotColorSpec h marks children ret)
    (data : LevelColoredSlotData h marks children ret) (v : V) (chosen : LevelSlotChosenLabels data v) (color : LevelSlotRootColor) :
    levelSlotSelectedColor data v = color ↔ levelSlotRootPredicate color data.markLabels data.childLabels data.fillerLabels v := by
  classical
  by_cases marked : data.markLabels v
  · have notChild : ¬ data.childLabels v := fun child => colors.disjoint v (data.markContained v marked) (data.childContained v child)
    have notFiller : ¬ data.fillerLabels v := fun filler => (data.fillerContained v filler).2.1 (data.markContained v marked)
    cases color <;> simp only [levelSlotSelectedColor, levelSlotRootPredicate, marked, notChild, notFiller] <;> simp
  · by_cases child : data.childLabels v
    · have notFiller : ¬ data.fillerLabels v := fun filler => (data.fillerContained v filler).2.2.1 (data.childContained v child)
      cases color <;> simp only [levelSlotSelectedColor, levelSlotRootPredicate,
        marked, child, notFiller] <;> simp
    · have filler : data.fillerLabels v := (chosen.resolve_left marked).resolve_left child
      cases color <;> simp only [levelSlotSelectedColor, levelSlotRootPredicate,
        marked, child, filler] <;> simp

theorem level_allocation_chosen_index_unique (allocation : LevelColoredSlotArray h marks children ret c)
    (i j : Fin c) (v : V) (first : LevelSlotChosenLabels (allocation.val i) v) (second : LevelSlotChosenLabels (allocation.val j) v) : i = j :=
  Classical.byContradiction (fun different => allocation.property.1 i j different v
    (level_slot_chosen_joined (allocation.val i) v first) (level_slot_chosen_joined (allocation.val j) v second))

end ReducibleFlow.Formal


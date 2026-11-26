module
public import LevelColoredSlotSplitJoin

@[expose] public section

/-! Exact colored block inverse maps, including the literal physical
return flag and every original selected label and designated root. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

open Classical

variable (colors : LevelSlotColorSpec h marks children ret)

include colors in
theorem level_colored_slot_join_marked (data : LevelColoredSlotData h marks children ret) (v : V) :
    levelColoredSlotJoinedLabels data v ∧ marks v ↔ data.markLabels v := by
  constructor
  · rintro ⟨member, marked⟩
    rcases member with chosen | child | filler | returned
    · exact chosen
    · exact False.elim (colors.disjoint v marked (data.childContained v child))
    · exact False.elim ((data.fillerContained v filler).2.1 marked)
    · exact False.elim ((colors.properReturn v returned.2).2.1 marked)
  · intro marked
    exact ⟨Or.inl marked, data.markContained v marked⟩

include colors in
theorem level_colored_slot_join_child (data : LevelColoredSlotData h marks children ret) (v : V) :
    levelColoredSlotJoinedLabels data v ∧ children v ↔ data.childLabels v := by
  constructor
  · rintro ⟨member, child⟩
    rcases member with marked | chosen | filler | returned
    · exact False.elim (colors.disjoint v (data.markContained v marked) child)
    · exact chosen
    · exact False.elim ((data.fillerContained v filler).2.2.1 child)
    · exact False.elim ((colors.properReturn v returned.2).2.2 child)
  · intro child
    exact ⟨Or.inr (Or.inl child), data.childContained v child⟩

theorem level_colored_slot_join_filler (data : LevelColoredSlotData h marks children ret) (v : V) :
    levelColoredSlotJoinedLabels data v ∧ LevelOrdinaryFiller h marks children ret v ↔ data.fillerLabels v := by
  constructor
  · rintro ⟨member, ordinary⟩
    rcases member with marked | child | chosen | returned
    · exact False.elim (ordinary.2.1 (data.markContained v marked))
    · exact False.elim (ordinary.2.2.1 (data.childContained v child))
    · exact chosen
    · exact False.elim (ordinary.2.2.2 returned.2)
  · intro filler
    exact ⟨Or.inr (Or.inr (Or.inl filler)), data.fillerContained v filler⟩

include colors in
theorem level_colored_slot_join_return (data : LevelColoredSlotData h marks children ret) (v : V) (returned : ret = some v) :
    levelColoredSlotJoinedLabels data v ↔ data.absorbed = true := by
  constructor
  · intro member
    have separate := colors.properReturn v returned
    rcases member with marked | child | filler | chosen
    · exact False.elim (separate.2.1 (data.markContained v marked))
    · exact False.elim (separate.2.2 (data.childContained v child))
    · exact False.elim ((data.fillerContained v filler).2.2.2 returned)
    · exact chosen.1
  · intro flag
    exact Or.inr (Or.inr (Or.inr ⟨flag, returned⟩))

include colors in
theorem level_colored_slot_join_return_flag (data : LevelColoredSlotData h marks children ret) :
    levelSlotAbsorbedReturnFlag (levelColoredSlotJoinedLabels data) ret = data.absorbed := by
  apply Bool.eq_iff_iff.mpr
  rw [level_slot_absorbed_return_flag_iff]
  constructor
  · rintro ⟨r, returned, member⟩
    exact (level_colored_slot_join_return colors data r returned).mp member
  · intro flag
    have present := data.returnPresent flag
    have exists_some (option : Option V) (present : option.isSome = true) : ∃ r, option = some r := by
      cases option with
      | none => cases present
      | some r => exact ⟨r, rfl⟩
    obtain ⟨r, returned⟩ := exists_some ret present
    exact ⟨r, returned, (level_colored_slot_join_return colors data r returned).mpr flag⟩

include colors in
theorem level_pointed_slot_split_join (data : LevelColoredSlotData h marks children ret) :
    levelPointedSlotSplit (levelColoredSlotJoin colors data) = data := by
  apply level_colored_slot_data_ext
  · funext v
    exact propext (level_colored_slot_join_marked colors data v)
  · funext v
    exact propext (level_colored_slot_join_child colors data v)
  · funext v
    exact propext (level_colored_slot_join_filler data v)
  · exact level_colored_slot_join_return_flag colors data
  · rfl

include colors in
theorem level_colored_slot_join_split (block : LevelPointedSlotBlock V h ret) :
    levelColoredSlotJoin colors (levelPointedSlotSplit (marks := marks) (children := children) block) = block := by
  apply Subtype.ext
  apply Prod.ext
  · funext v
    apply propext
    constructor
    · intro member
      rcases member with marked | child | filler | returned
      · exact marked.1
      · exact child.1
      · exact filler.1
      · obtain ⟨r, physical, chosen⟩ :=
          (level_slot_absorbed_return_flag_iff block.val.1 ret).mp returned.1
        have same : r = v := Option.some.inj (physical.symm.trans returned.2)
        exact same ▸ chosen
    · intro member
      by_cases returned : ret = some v
      · exact Or.inr (Or.inr (Or.inr ⟨(level_slot_absorbed_return_flag_iff block.val.1 ret).mpr ⟨v, returned, member⟩,
          returned⟩))
      · by_cases marked : marks v
        · exact Or.inl ⟨member, marked⟩
        · by_cases child : children v
          · exact Or.inr (Or.inl ⟨member, child⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨member, block.property.entryExcluded v member, marked, child, returned⟩))
  · rfl

end ReducibleFlow.Formal


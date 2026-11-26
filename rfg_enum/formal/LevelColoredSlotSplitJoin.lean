module
public import LevelColoredSlotFamilies

@[expose] public section

/-! Split a literal pointed block into its three colors and physical
return, or join independent colored selections to a literal block. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

open Classical

noncomputable def levelPointedSlotSplit (block : LevelPointedSlotBlock V h ret) :
    LevelColoredSlotData h marks children ret where
  markLabels := fun v => block.val.1 v ∧ marks v
  childLabels := fun v => block.val.1 v ∧ children v
  fillerLabels := fun v => block.val.1 v ∧ LevelOrdinaryFiller h marks children ret v
  absorbed := levelSlotAbsorbedReturnFlag block.val.1 ret
  root := block.val.2
  markContained := fun _ => And.right
  childContained := fun _ => And.right
  fillerContained := fun _ => And.right
  returnPresent := by
    intro flag
    obtain ⟨r, returned, _⟩ := (level_slot_absorbed_return_flag_iff block.val.1 ret).mp flag
    rw [returned]
    rfl
  rootSelected := by
    by_cases marked : marks block.val.2
    · exact Or.inl ⟨block.property.rootMember, marked⟩
    · by_cases child : children block.val.2
      · exact Or.inr (Or.inl ⟨block.property.rootMember, child⟩)
      · exact Or.inr (Or.inr ⟨block.property.rootMember,
          block.property.entryExcluded _ block.property.rootMember, marked, child, block.property.rootNonreturn⟩)

variable (colors : LevelSlotColorSpec h marks children ret)

include colors in
theorem level_colored_slot_root_nonreturn (data : LevelColoredSlotData h marks children ret) : ret ≠ some data.root := by
  intro returned
  have separate := colors.properReturn data.root returned
  rcases data.rootSelected with marked | child | filler
  · exact separate.2.1 (data.markContained _ marked)
  · exact separate.2.2 (data.childContained _ child)
  · exact (data.fillerContained _ filler).2.2.2 returned

def levelColoredSlotJoin (data : LevelColoredSlotData h marks children ret) : LevelPointedSlotBlock V h ret :=
  ⟨(levelColoredSlotJoinedLabels data, data.root), {
    rootMember := data.rootSelected.elim Or.inl (fun selected => Or.inr (selected.imp id Or.inl))
    entryExcluded := by
      intro v member
      rcases member with marked | child | filler | returned
      · exact colors.markNonroot v (data.markContained v marked)
      · exact colors.childNonroot v (data.childContained v child)
      · exact (data.fillerContained v filler).1
      · exact (colors.properReturn v returned.2).1
    rootNonreturn := level_colored_slot_root_nonreturn colors data
  }⟩

end ReducibleFlow.Formal


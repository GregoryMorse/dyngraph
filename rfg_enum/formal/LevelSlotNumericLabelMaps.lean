module
public import LevelSlotNumericFamilies

@[expose] public section

/-! Both inverse maps between exact numerical colored slots and the
actual contained selections with a designated root in its fixed color. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}

variable (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
  (m x z : Nat) (absorbed : Bool) (color : LevelSlotRootColor)

noncomputable def levelSlotNumericJoin (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (admissible : absorbed = true → ret.isSome = true)
    (selection : LevelSlotRootedSelections listing markPool childPool fillerPool m x z color) :
    LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color := by
  let data : LevelColoredSlotData h marks children ret := {
    markLabels := selection.fst.1.val
    childLabels := selection.fst.2.1.val
    fillerLabels := selection.fst.2.2.val
    absorbed := absorbed
    root := selection.snd.val
    markContained := fun v hit => pools.marked v (selection.fst.1.property.1 v hit)
    childContained := fun v hit => pools.child v (selection.fst.2.1.property.1 v hit)
    fillerContained := fun v hit => pools.filler v (selection.fst.2.2.property.1 v hit)
    returnPresent := admissible
    rootSelected := by
      cases color with
      | mark => exact Or.inl selection.snd.property
      | child => exact Or.inr (Or.inl selection.snd.property)
      | filler => exact Or.inr (Or.inr selection.snd.property)
  }
  exact ⟨data, {
    marked := selection.fst.1.property.1
    child := selection.fst.2.1.property.1
    filler := selection.fst.2.2.property.1
    markSize := selection.fst.1.property.2
    childSize := selection.fst.2.1.property.2
    fillerSize := selection.fst.2.2.property.2
    returnFlag := rfl
    rootColor := selection.snd.property
  }⟩

def levelSlotNumericExtract (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :
    LevelSlotRootedSelections listing markPool childPool fillerPool m x z color :=
  ⟨(⟨data.val.markLabels, data.property.marked, data.property.markSize⟩,
    ⟨data.val.childLabels, data.property.child, data.property.childSize⟩,
    ⟨data.val.fillerLabels, data.property.filler, data.property.fillerSize⟩),
    ⟨data.val.root, data.property.rootColor⟩⟩

theorem level_slot_numeric_extract_join (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (admissible : absorbed = true → ret.isSome = true)
    (selection : LevelSlotRootedSelections listing markPool childPool fillerPool m x z color) :
    levelSlotNumericExtract listing markPool childPool fillerPool m x z absorbed color
      (levelSlotNumericJoin listing markPool childPool fillerPool m x z absorbed color pools admissible selection) = selection := rfl

theorem level_slot_numeric_join_extract (pools : LevelSlotPoolSpec h marks children ret markPool childPool fillerPool)
    (admissible : absorbed = true → ret.isSome = true)
    (data : LevelSlotNumericStratum listing h marks children ret markPool childPool fillerPool m x z absorbed color) :
    levelSlotNumericJoin listing markPool childPool fillerPool m x z absorbed color pools admissible
      (levelSlotNumericExtract listing markPool childPool fillerPool m x z absorbed color data) = data := by
  apply Subtype.ext
  exact level_colored_slot_data_ext rfl rfl rfl data.property.returnFlag.symm rfl

end ReducibleFlow.Formal


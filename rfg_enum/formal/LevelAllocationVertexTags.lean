module
public import LevelAllocationSelectedColors

@[expose] public section

/-! Every original vertex has its actual entry/return, selected
slot/color/root-bit, or unallocated tag. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

abbrev LevelAllocationVertexTag (c : Nat) := Sum Bool (Option (Fin c × LevelSlotRootColor × Bool))

noncomputable def levelAllocationVertexTag (allocation : LevelColoredSlotArray h marks children ret c) (v : V) :
    LevelAllocationVertexTag c :=
  if v = h then .inl false else if ret = some v then .inl true else
    if chosen : ∃ i, LevelSlotChosenLabels (allocation.val i) v then
      .inr (some (Classical.choose chosen,
        levelSlotSelectedColor (allocation.val (Classical.choose chosen)) v,
        decide (v = (allocation.val (Classical.choose chosen)).root)))
    else .inr none

theorem level_allocation_tag_entry (allocation : LevelColoredSlotArray h marks children ret c) (v : V) :
    levelAllocationVertexTag allocation v = .inl false ↔ v = h := by
  by_cases entry : v = h
  · simp [levelAllocationVertexTag, entry]
  · by_cases returned : ret = some v
    · simp [levelAllocationVertexTag, entry, returned]
    · by_cases chosen : ∃ i, LevelSlotChosenLabels (allocation.val i) v <;>
        simp [levelAllocationVertexTag, entry, returned, chosen]

theorem level_allocation_tag_return (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (v : V) :
    levelAllocationVertexTag allocation v = .inl true ↔ ret = some v := by
  by_cases returned : ret = some v
  · have entry : v ≠ h := (colors.properReturn v returned).1
    simp [levelAllocationVertexTag, entry, returned]
  · by_cases entry : v = h
    · subst v
      simp [levelAllocationVertexTag, returned]
    · by_cases chosen : ∃ i, LevelSlotChosenLabels (allocation.val i) v <;>
        simp [levelAllocationVertexTag, entry, returned, chosen]

theorem level_allocation_tag_unallocated (allocation : LevelColoredSlotArray h marks children ret c) (v : V) :
    levelAllocationVertexTag allocation v = .inr none ↔
    v ≠ h ∧ ret ≠ some v ∧ ¬ ∃ i, LevelSlotChosenLabels (allocation.val i) v := by
  by_cases entry : v = h
  · simp [levelAllocationVertexTag, entry]
  · by_cases returned : ret = some v
    · simp [levelAllocationVertexTag, entry, returned]
    · by_cases chosen : ∃ i, LevelSlotChosenLabels (allocation.val i) v <;>
        simp [levelAllocationVertexTag, entry, returned, chosen]

theorem level_allocation_tag_slot (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c) (i : Fin c)
    (color : LevelSlotRootColor) (rootBit : Bool) (v : V) :
    levelAllocationVertexTag allocation v = .inr (some (i, color, rootBit)) ↔
    levelSlotRootPredicate color (allocation.val i).markLabels (allocation.val i).childLabels (allocation.val i).fillerLabels v ∧
      decide (v = (allocation.val i).root) = rootBit := by
  constructor
  · intro tagged
    by_cases entry : v = h
    · simp [levelAllocationVertexTag, entry] at tagged
    by_cases returned : ret = some v
    · simp [levelAllocationVertexTag, entry, returned] at tagged
    by_cases chosen : ∃ j, LevelSlotChosenLabels (allocation.val j) v
    · rw [levelAllocationVertexTag, ite_eq_right entry, ite_eq_right returned, dite_eq_left chosen] at tagged
      have tuple := Option.some.inj (Sum.inr.inj tagged)
      have index : Classical.choose chosen = i := congrArg Prod.fst tuple
      have colorEqual := congrArg (fun cell : Fin c × LevelSlotRootColor × Bool => cell.2.1) tuple
      have bitEqual := congrArg (fun cell : Fin c × LevelSlotRootColor × Bool => cell.2.2) tuple
      have member := Classical.choose_spec chosen
      rw [index] at colorEqual bitEqual member
      exact ⟨(level_slot_selected_color_iff colors (allocation.val i) v member color).mp colorEqual, bitEqual⟩
    · simp [levelAllocationVertexTag, entry, returned, chosen] at tagged
  · rintro ⟨selected, bitEqual⟩
    have member := level_slot_color_chosen (allocation.val i) v color selected
    have entry := level_slot_chosen_nonentry colors (allocation.val i) v member
    have returned := level_slot_chosen_nonreturn colors (allocation.val i) v member
    have chosen : ∃ j, LevelSlotChosenLabels (allocation.val j) v := ⟨i, member⟩
    have index := level_allocation_chosen_index_unique allocation (Classical.choose chosen) i v
      (Classical.choose_spec chosen) member
    have colorEqual := (level_slot_selected_color_iff colors (allocation.val i) v member color).mpr selected
    rw [levelAllocationVertexTag, ite_eq_right entry, ite_eq_right returned, dite_eq_left chosen, index, colorEqual, bitEqual]

end ReducibleFlow.Formal


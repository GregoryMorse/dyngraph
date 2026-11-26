module
public import LevelOrderedSlotColorDisjointness

@[expose] public section

/-! The original sum(r_i) <= rho guard is equivalent to unique physical
return absorption, including the no-return and empty-slot cases. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

open Classical

def levelOrderedSlotAbsorbedCount (data : Fin c → LevelColoredSlotData h marks children ret) : Nat :=
  ((finListing c).elements.map (fun i => bitValue (data i).absorbed)).sum

variable (data : Fin c → LevelColoredSlotData h marks children ret)

theorem level_ordered_slot_absorbed_count_selection :
    levelOrderedSlotAbsorbedCount data = selectionSize (finListing c).elements (fun i => (data i).absorbed = true) := by
  rw [bipartite_selection_degree_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases (data i).absorbed <;> simp [bitValue]

theorem level_ordered_slot_exclusive_return_budget (exclusive : LevelOrderedSlotReturnExclusive data) :
    levelOrderedSlotAbsorbedCount data ≤ bitValue ret.isSome := by
  rw [level_ordered_slot_absorbed_count_selection,
    selection_size_unique_bit_indicator (finListing c) (fun i => (data i).absorbed = true) exclusive,
    bit_value_decide]
  by_cases used : ∃ i, (data i).absorbed = true
  · rw [ite_eq_left used]
    obtain ⟨i, flag⟩ := used
    have present := (data i).returnPresent flag
    rw [present]
    exact Nat.le_refl 1
  · rw [ite_eq_right used]
    exact Nat.zero_le _

theorem level_ordered_slot_return_budget_exclusive (bounded : levelOrderedSlotAbsorbedCount data ≤ bitValue ret.isSome) :
    LevelOrderedSlotReturnExclusive data := by
  have atMostOne : levelOrderedSlotAbsorbedCount data ≤ 1 := by
    have bitBound : bitValue ret.isSome ≤ 1 := by cases ret.isSome <;> simp [bitValue]
    exact Nat.le_trans bounded bitBound
  rw [level_ordered_slot_absorbed_count_selection] at atMostOne
  let selected := subtypeListing (finListing c) (fun i => (data i).absorbed = true)
  have lengthBound : selected.elements.length ≤ 1 := by
    rw [selection_size_listing]
    exact atMostOne
  intro i j first second
  have firstMem := selected.complete ⟨i, first⟩
  have secondMem := selected.complete ⟨j, second⟩
  cases image : selected.elements with
  | nil => simp only [image, List.not_mem_nil] at firstMem
  | cons a rest =>
      cases rest with
      | nil =>
          simp only [image, List.mem_singleton] at firstMem secondMem
          exact congrArg Subtype.val (firstMem.trans secondMem.symm)
      | cons b tail =>
          simp only [image, List.length_cons] at lengthBound
          omega

theorem level_ordered_slot_return_budget_iff :
    levelOrderedSlotAbsorbedCount data ≤ bitValue ret.isSome ↔ LevelOrderedSlotReturnExclusive data :=
  ⟨level_ordered_slot_return_budget_exclusive data, level_ordered_slot_exclusive_return_budget data⟩

theorem level_ordered_slot_joined_numeric_disjoint_iff (colors : LevelSlotColorSpec h marks children ret) :
    LevelOrderedSlotJoinedDisjoint data ↔
      LevelOrderedSlotColorDisjoint data ∧ levelOrderedSlotAbsorbedCount data ≤ bitValue ret.isSome := by
  rw [level_ordered_slot_joined_disjoint_iff colors data, level_ordered_slot_return_budget_iff]

end ReducibleFlow.Formal


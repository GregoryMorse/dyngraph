module
public import LevelSlotRecursiveCompleteOuterLoop

@[expose] public section

/-! Genuine well-founded numeric refined G execution. All recursive
calls decrease parent size on complete supported signature words.
The full original-family correctness theorem is still required. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target
      (fun _ word i key => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
        (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
        (word.val i).val.absorbed key)
  else 0
termination_by parentSize
decreasing_by exact level_slot_signature_word_recursive_decrease word i

theorem level_refined_native_coefficient_unfold (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) :
    levelRefinedNativeCoefficient parentSize mu chi parentReturn target =
    if mu + chi + bitValue parentReturn ≤ parentSize then
      levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target
        (fun _ word i key => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
          (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
          (word.val i).val.absorbed key)
    else 0 := by
  rw [levelRefinedNativeCoefficient]

theorem level_refined_native_coefficient_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeCoefficient parentSize mu chi parentReturn target = 0 := by
  rw [level_refined_native_coefficient_unfold, ite_eq_right invalid]

end ReducibleFlow.Formal


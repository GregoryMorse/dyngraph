module
public import LevelNumericInputFrameInventory

@[expose] public section

/-! The exact ORIGINAL numeric graph coefficient satisfies the complete
native outer-loop master equation, with canonical smaller graph coefficients. -/
namespace ReducibleFlow.Formal

theorem level_numeric_marked_coefficient_master_valid (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) (guard : mu + chi + bitValue parentReturn ≤ parentSize) :
    levelNumericMarkedCoefficient parentSize mu chi parentReturn
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
    levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target
      (fun _ word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val)) :=
  level_numeric_marked_coefficient_master_frame (levelNumericInputListing parentSize mu chi parentReturn)
    (levelNumericInputEntry parentSize mu chi parentReturn)
    (@LevelNumericInputMark parentSize mu chi parentReturn) (@LevelNumericInputChild parentSize mu chi parentReturn)
    (levelNumericInputReturn parentSize mu chi parentReturn) (levelNumericInputColorSpec parentSize mu chi parentReturn)
    parentSize mu chi parentReturn (level_numeric_input_parent_size parentSize mu chi parentReturn guard)
    (level_numeric_input_mark_count parentSize mu chi parentReturn) (level_numeric_input_child_count parentSize mu chi parentReturn)
    (level_numeric_input_return_flag parentSize mu chi parentReturn) target

theorem level_numeric_marked_coefficient_master (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) :
    levelNumericMarkedCoefficient parentSize mu chi parentReturn
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) =
    if mu + chi + bitValue parentReturn ≤ parentSize then
      levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target
        (fun _ word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val))
    else 0 := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [ite_eq_left guard]
    exact level_numeric_marked_coefficient_master_valid parentSize mu chi parentReturn target guard
  · rw [ite_eq_right guard]
    exact level_numeric_marked_coefficient_wrong_budget parentSize mu chi parentReturn
      (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) (by omega)

end ReducibleFlow.Formal


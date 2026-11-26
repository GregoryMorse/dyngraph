module
public import LevelNumericMarkedCoefficientMaster

@[expose] public section

/-! Genuine native refined G equals the ORIGINAL complete graph-family
coefficient, universally over parent sizes, budgets, flags and finite keys. -/
namespace ReducibleFlow.Formal

theorem level_refined_native_coefficient_correct (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) :
    levelRefinedNativeCoefficient parentSize mu chi parentReturn target =
      levelNumericMarkedCoefficient parentSize mu chi parentReturn
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) := by
  induction parentSize using Nat.strongRecOn generalizing mu chi parentReturn with
  | ind parentSize ih =>
      rw [level_refined_native_coefficient_unfold, level_numeric_marked_coefficient_master]
      by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
      · rw [ite_eq_left guard, ite_eq_left guard]
        apply congrArg (levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn target)
        funext c word i key
        exact ih ((word.val i).val.size - 1) (level_slot_signature_word_recursive_decrease word i)
          (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
          (word.val i).val.absorbed key
      · rw [ite_eq_right guard, ite_eq_right guard]

end ReducibleFlow.Formal


module
public import LevelReturnShooterCoordinates

@[expose] public section

/-! Lossless FULL/nonreturn child-word conversion on its exact support.
Invalid lifts have an explicit zero branch in the executable adapter. -/
namespace ReducibleFlow.Formal

abbrev LevelChildWordFullReturnSupport {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Prop :=
  ∀ child, bitValue (word child).2 ≤ (word child).1.val

abbrev LevelChildWordLiftReturnSupport {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Prop :=
  ∀ child, (word child).1.val + bitValue (word child).2 ≤ parentSize

def levelChildWordWithoutReturn {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) :
    LevelChildDegreeWord parentSize chi :=
  fun child => (⟨(word child).1.val - bitValue (word child).2,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (word child).1.isLt⟩, (word child).2)

def levelChildWordWithReturn {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (supported : LevelChildWordLiftReturnSupport word) : LevelChildDegreeWord parentSize chi :=
  fun child => (⟨(word child).1.val + bitValue (word child).2, Nat.lt_succ_of_le (supported child)⟩, (word child).2)

theorem level_child_word_without_return_shots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) :
    levelChildDegreeWordShots (levelChildWordWithoutReturn word) = levelChildDegreeWordShots word := rfl

theorem level_child_word_with_return_shots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (supported : LevelChildWordLiftReturnSupport word) :
    levelChildDegreeWordShots (levelChildWordWithReturn word supported) = levelChildDegreeWordShots word := rfl

theorem level_child_word_without_return_supported {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (supported : LevelChildWordFullReturnSupport word) :
    LevelChildWordLiftReturnSupport (levelChildWordWithoutReturn word) := by
  intro child
  change (word child).1.val - bitValue (word child).2 + bitValue (word child).2 ≤ parentSize
  rw [Nat.sub_add_cancel (supported child)]
  exact Nat.le_of_lt_succ (word child).1.isLt

theorem level_child_word_with_return_supported {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (supported : LevelChildWordLiftReturnSupport word) :
    LevelChildWordFullReturnSupport (levelChildWordWithReturn word supported) := by
  intro child
  change bitValue (word child).2 ≤ (word child).1.val + bitValue (word child).2
  omega

theorem level_child_word_remove_restore_return {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (supported : LevelChildWordLiftReturnSupport word) :
    levelChildWordWithoutReturn (levelChildWordWithReturn word supported) = word := by
  funext child
  apply Prod.ext
  · apply Fin.ext
    exact Nat.add_sub_cancel_right _ _
  · rfl

theorem level_child_word_restore_remove_return {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi)
    (supported : LevelChildWordFullReturnSupport word) :
    levelChildWordWithReturn (levelChildWordWithoutReturn word)
      (level_child_word_without_return_supported word supported) = word := by
  funext child
  apply Prod.ext
  · apply Fin.ext
    exact Nat.sub_add_cancel (supported child)
  · rfl

def levelNativeNonReturnNamedChildCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) : Nat :=
  if supported : LevelChildWordLiftReturnSupport word then
    levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn
      (levelChildWordWithReturn word supported) returnIn
  else 0

theorem level_native_nonreturn_named_child_supported (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (supported : LevelChildWordLiftReturnSupport word) :
    levelNativeNonReturnNamedChildCoefficient parentSize mu chi parentReturn word returnIn =
      levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn
        (levelChildWordWithReturn word supported) returnIn := by
  rw [levelNativeNonReturnNamedChildCoefficient, dite_eq_left supported]

theorem level_native_nonreturn_named_child_unsupported (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (unsupported : ¬ LevelChildWordLiftReturnSupport word) :
    levelNativeNonReturnNamedChildCoefficient parentSize mu chi parentReturn word returnIn = 0 := by
  rw [levelNativeNonReturnNamedChildCoefficient, dite_eq_right unsupported]

theorem level_native_full_named_child_remove_return (parentSize mu chi : Nat) (parentReturn : Bool)
    (word : LevelChildDegreeWord parentSize chi) (returnIn : Nat) (supported : LevelChildWordFullReturnSupport word) :
    levelNativeNonReturnNamedChildCoefficient parentSize mu chi parentReturn (levelChildWordWithoutReturn word) returnIn =
      levelRefinedNativeNamedChildCoefficient parentSize mu chi parentReturn word returnIn := by
  rw [level_native_nonreturn_named_child_supported parentSize mu chi parentReturn (levelChildWordWithoutReturn word) returnIn
    (level_child_word_without_return_supported word supported), level_child_word_restore_remove_return word supported]

end ReducibleFlow.Formal


module
public import LevelCompleteFixedSlotCounts

/-! Literal ordered-slot label arithmetic, expressed with primitive
eliminators rather than compiler-shared matching helpers. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Choose each colored label subset and then its designated root. -/
def recursiveSlotLabelWeight (marks children fillers : Nat) (present : Bool) (signature : LevelSlotSignature) : Nat :=
  let m := signature.markCount
  let x := signature.childCount
  let z := levelSlotSignatureFiller signature
  if m+x+bitValue signature.absorbed≤signature.size ∧ (!signature.absorbed || present)=true then
    Binomial marks m * Binomial children x * Binomial fillers z *
      LevelSlotRootColor.casesOn signature.rootColor m x z else 0

theorem recursive_slot_label_native marks children fillers present signature :
    recursiveSlotLabelWeight marks children fillers present signature=
      levelSlotMasterLabelFactor marks children fillers signature.size signature.markCount signature.childCount
        signature.absorbed present signature.rootColor := by
  unfold recursiveSlotLabelWeight levelSlotMasterLabelFactor levelSlotLabelFactor
  have root : LevelSlotRootColor.casesOn signature.rootColor signature.markCount signature.childCount
      (levelSlotSignatureFiller signature)=levelSlotRootChoiceCount signature.rootColor signature.markCount
        signature.childCount (levelSlotSignatureFiller signature) := by cases signature.rootColor <;> rfl
  by_cases size : signature.markCount+signature.childCount+bitValue signature.absorbed≤signature.size
  · by_cases returned : (!signature.absorbed || present)=true
    · simp only [size,returned,and_self,ite_true,root]
      rfl
    · simp [size,returned]
  · simp only [size,false_and,ite_false]

/-- The remaining three label pools are updated after every ordered slot. -/
def recursiveSequentialLabels (marks children fillers : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  List.rec (fun _ _ _ => 1)
    (fun signature _ prior a b c => recursiveSlotLabelWeight a b c present signature *
      prior (a-signature.markCount) (b-signature.childCount) (c-levelSlotSignatureFiller signature))
    signatures marks children fillers

theorem recursive_sequential_labels_native marks children fillers present signatures :
    recursiveSequentialLabels marks children fillers present signatures=
      levelSequentialSlotLabelFactor marks children fillers present signatures := by
  induction signatures generalizing marks children fillers with
  | nil => rfl
  | cons signature rest ih =>
    change recursiveSlotLabelWeight marks children fillers present signature *
      recursiveSequentialLabels (marks-signature.markCount) (children-signature.childCount)
        (fillers-levelSlotSignatureFiller signature) present rest=_
    rw [recursive_slot_label_native,ih]
    rfl

/-- Global mark/child/return conservation is checked before the slot product. -/
def recursiveCompleteLabels (marks children fillers : Nat) (present : Bool) (signatures : List LevelSlotSignature) : Nat :=
  if levelSlotSignatureBudgetGuard marks children present signatures=true then
    recursiveSequentialLabels marks children fillers present signatures else 0

theorem recursive_complete_labels_native marks children fillers present signatures :
    recursiveCompleteLabels marks children fillers present signatures=
      levelCompleteSlotLabelFactor marks children fillers present signatures := by
  simp only [recursiveCompleteLabels,levelCompleteSlotLabelFactor,recursive_sequential_labels_native]

end ReducibleFlow.Statement

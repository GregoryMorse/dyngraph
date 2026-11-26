module
public import RecursiveLevelSums

/-! Closed finite numerical evaluation of every marked-level G coefficient.
There is no supplied R/M table or future-count oracle. Every continuation
in the successor step is the previous iterate at a strictly smaller size. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

abbrev RecursiveLevelLookup := ∀ parentSize marks children : Nat, ∀ returned : Bool,
  LevelFiniteRefinedKey parentSize children → Nat

/-- One literal full signature/key/own/assembly convolution, guarded by the
three actual non-entry color budgets. -/
def recursiveLevelStep (prior : RecursiveLevelLookup) : RecursiveLevelLookup :=
  fun parentSize marks children returned target =>
    if marks+children+bitValue returned≤parentSize then
      recursiveOuter parentSize marks children returned target (fun _ word i key =>
        prior ((word.val i).val.size-1) (levelSlotRecursiveMarkBudget (word.val i).val)
          (levelSlotRecursiveChildBudget (word.val i).val) (word.val i).val.absorbed key)
    else 0

/-- Ordinary finite iteration, starting with the identically zero table. -/
def recursiveLevelFuel (fuel : Nat) : RecursiveLevelLookup :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => recursiveLevelStep prior) fuel

/-- Dimension+1 iterations include the empty-cone seed as well as every
strictly smaller descendant; larger iteration counts give the same answer. -/
def recursiveLevelValue (parentSize marks children : Nat) (returned : Bool)
    (target : LevelFiniteRefinedKey parentSize children) : Nat :=
  recursiveLevelFuel (parentSize+1) parentSize marks children returned target

end ReducibleFlow.Statement

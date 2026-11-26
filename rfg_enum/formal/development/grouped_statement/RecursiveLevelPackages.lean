module
public import RecursiveLevelModels
public import TowerLevelPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

theorem recursive_level_step_smaller parentSize marks children returned target
    (first second : RecursiveLevelLookup)
    (same : ∀ size, size<parentSize → ∀ a b flag key, first size a b flag key=second size a b flag key) :
    recursiveLevelStep first parentSize marks children returned target=
      recursiveLevelStep second parentSize marks children returned target := by
  unfold recursiveLevelStep
  split
  · apply congrArg (recursiveOuter parentSize marks children returned target)
    funext cones word i key
    exact same _ (level_slot_signature_word_recursive_decrease word i) _ _ _ _
  · rfl

theorem recursive_level_fuel_native (fuel : Nat) :
    ∀ parentSize, parentSize<fuel → ∀ marks children returned target,
      recursiveLevelFuel fuel parentSize marks children returned target=
        levelRefinedNativeCoefficient parentSize marks children returned target := by
  induction fuel with
  | zero => intro parentSize impossible; exact False.elim (Nat.not_lt_zero _ impossible)
  | succ fuel ih =>
    intro parentSize enough marks children returned target
    change recursiveLevelStep (recursiveLevelFuel fuel) parentSize marks children returned target=_
    rw [recursiveLevelStep,level_refined_native_coefficient_unfold]
    split
    · rw [recursive_outer_native]
      apply congrArg (levelSlotRecursiveCompleteOuterCoefficient parentSize marks children returned target)
      funext cones word i key
      exact ih _ (by have smaller := level_slot_signature_word_recursive_decrease word i; omega) _ _ _ _
    · rfl

theorem recursive_level_value_native parentSize marks children returned target :
    recursiveLevelValue parentSize marks children returned target=
      levelRefinedNativeCoefficient parentSize marks children returned target :=
  recursive_level_fuel_native (parentSize+1) parentSize (Nat.lt_succ_self _) marks children returned target

theorem recursive_level_numeric_count parentSize marks children returned target :
    recursiveLevelValue parentSize marks children returned target=
      levelNumericMarkedCoefficient parentSize marks children returned
        (levelFiniteRefinedEntry target) (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) :=
  (recursive_level_value_native _ _ _ _ _).trans (level_refined_native_coefficient_correct _ _ _ _ _)

theorem recursive_level_recurrence parentSize marks children returned target :
    recursiveLevelValue parentSize marks children returned target=
      recursiveLevelStep recursiveLevelValue parentSize marks children returned target := by
  rw [recursive_level_value_native,recursiveLevelStep]
  simp only [recursive_level_value_native,recursive_outer_native]
  exact level_refined_native_coefficient_unfold _ _ _ _ _

theorem recursive_level_fuel_sufficient fuel parentSize (enough : parentSize<fuel) marks children returned target :
    recursiveLevelFuel fuel parentSize marks children returned target=
      recursiveLevelValue parentSize marks children returned target :=
  (recursive_level_fuel_native fuel parentSize enough marks children returned target).trans
    (recursive_level_value_native _ _ _ _ _).symm

theorem recursive_level_invalid parentSize marks children returned target
    (invalid : ¬ marks+children+bitValue returned≤parentSize) :
    recursiveLevelValue parentSize marks children returned target=0 :=
  (recursive_level_value_native _ _ _ _ _).trans
    (level_refined_native_coefficient_invalid _ _ _ _ _ invalid)

universe u
theorem recursive_level_input_count {V : Type u} (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children)) :
    Nat.card {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val} =
      recursiveLevelValue (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target :=
  (native_card_eq_nat_card ⟨subtypeListing
    (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
    (fun graph => levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
      (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val)⟩).symm.trans
    ((level_marked_input_native_coefficient_count listing colors target).trans
      (recursive_level_value_native _ _ _ _ _).symm)

end ReducibleFlow.Statement

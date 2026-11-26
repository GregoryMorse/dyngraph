module
public import LevelNativeFullChildReturnFrames

@[expose] public section

/-! Genuine root and return-augmented native FULL-key histogram interfaces
at the original G inputs, with complete source and invalid-input bridges. -/
namespace ReducibleFlow.Formal

def levelRootNativeFullChildReturnMarginal (vertices mu chi : Nat)
    (wanted : LevelBoundedDegreeShot (vertices - 1) → Nat) (returnIn : Nat) : Nat :=
  if vertices = 0 then 0 else levelRefinedNativeFullChildReturnMarginal (vertices - 1) mu chi false wanted returnIn

def levelReturnNativeFullChildReturnMarginal (vertices mu chi : Nat)
    (wanted : LevelBoundedDegreeShot vertices → Nat) (returnIn : Nat) : Nat :=
  levelRefinedNativeFullChildReturnMarginal vertices mu chi true wanted returnIn

theorem level_root_native_full_child_return_empty (mu chi : Nat)
    (wanted : LevelBoundedDegreeShot 0 → Nat) (returnIn : Nat) :
    levelRootNativeFullChildReturnMarginal 0 mu chi wanted returnIn = 0 := by
  rw [levelRootNativeFullChildReturnMarginal, ite_eq_left rfl]

theorem level_root_native_full_child_return_invalid (vertices mu chi : Nat)
    (wanted : LevelBoundedDegreeShot (vertices - 1) → Nat) (returnIn : Nat)
    (outside : vertices - 1 < mu + chi) :
    levelRootNativeFullChildReturnMarginal vertices mu chi wanted returnIn = 0 := by
  unfold levelRootNativeFullChildReturnMarginal
  by_cases empty : vertices = 0
  · exact ite_eq_left empty
  · rw [ite_eq_right empty]
    exact level_refined_native_marginal_invalid (vertices - 1) mu chi false _ (by simp only [bitValue]; omega)

theorem level_return_native_full_child_return_invalid (vertices mu chi : Nat)
    (wanted : LevelBoundedDegreeShot vertices → Nat) (returnIn : Nat) (outside : vertices < mu + chi + 1) :
    levelReturnNativeFullChildReturnMarginal vertices mu chi wanted returnIn = 0 :=
  level_refined_native_marginal_invalid vertices mu chi true _ (by simp only [bitValue]; omega)

theorem level_root_native_full_child_return_source_count (vertices mu chi : Nat)
    (wanted : LevelBoundedDegreeShot (vertices - 1) → Nat) (returnIn : Nat)
    (nonempty : vertices ≠ 0) (guard : mu + chi ≤ vertices - 1) :
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing (vertices - 1) mu chi false)
        (levelNumericInputEntry (vertices - 1) mu chi false)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn (vertices - 1) mu chi false))
      (LevelMarkedFullChildReturnSelection (levelNumericInputListing (vertices - 1) mu chi false) LevelNumericInputChild
        (levelNumericInputReturn (vertices - 1) mu chi false)
        (levelLiftFiniteChildHistogram (vertices - 1) wanted) returnIn)⟩ =
          levelRootNativeFullChildReturnMarginal vertices mu chi wanted returnIn := by
  rw [levelRootNativeFullChildReturnMarginal, ite_eq_right nonempty]
  exact level_numeric_native_full_child_return_count (vertices - 1) mu chi false wanted returnIn (by
    simp only [bitValue, Nat.add_zero]
    exact guard)

theorem level_return_native_full_child_return_source_count (vertices mu chi : Nat)
    (wanted : LevelBoundedDegreeShot vertices → Nat) (returnIn : Nat) (guard : mu + chi + 1 ≤ vertices) :
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing vertices mu chi true)
        (levelNumericInputEntry vertices mu chi true)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn vertices mu chi true))
      (LevelMarkedFullChildReturnSelection (levelNumericInputListing vertices mu chi true) LevelNumericInputChild
        (levelNumericInputReturn vertices mu chi true) (levelLiftFiniteChildHistogram vertices wanted) returnIn)⟩ =
          levelReturnNativeFullChildReturnMarginal vertices mu chi wanted returnIn :=
  level_numeric_native_full_child_return_count vertices mu chi true wanted returnIn guard

end ReducibleFlow.Formal


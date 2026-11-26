module
public import LevelRefinedNativeMarginals

@[expose] public section

/-! Complete executable child/return checks retain EVERY natural histogram
tag and the literal full return in-degree after finite-key lifting. -/
namespace ReducibleFlow.Formal

def levelLiftFiniteChildHistogram (parentSize : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (tag : Nat × Bool) : Nat :=
  if inside : tag.1 ≤ parentSize then wanted (⟨tag.1, Nat.lt_succ_of_le inside⟩, tag.2) else 0

def levelNativeChildReturnCheck (parentSize chi : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (returnIn : Nat) (key : LevelFiniteRefinedKey parentSize chi) : Bool :=
  ((levelBoundedDegreeShotListing parentSize).elements.all (fun tag => decide ((key.2.1 tag).val = wanted tag))) &&
    decide (key.2.2.val = returnIn)

theorem level_native_child_return_check (parentSize chi : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (returnIn : Nat) (key : LevelFiniteRefinedKey parentSize chi) :
    levelNativeChildReturnCheck parentSize chi wanted returnIn key = true ↔
      (∀ tag, (key.2.1 tag).val = wanted tag) ∧ key.2.2.val = returnIn := by
  simp only [levelNativeChildReturnCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨histogram, returned⟩
    exact ⟨fun tag => histogram tag ((levelBoundedDegreeShotListing parentSize).complete tag), returned⟩
  · rintro ⟨histogram, returned⟩
    exact ⟨fun tag _ => histogram tag, returned⟩

theorem level_native_child_return_check_lift (parentSize chi : Nat) (wanted : LevelBoundedDegreeShot parentSize → Nat)
    (returnIn : Nat) (key : LevelFiniteRefinedKey parentSize chi) :
    levelNativeChildReturnCheck parentSize chi wanted returnIn key = true ↔
      (∀ tag, levelFiniteRefinedHistogram key tag = levelLiftFiniteChildHistogram parentSize wanted tag) ∧
        levelFiniteRefinedReturn key = returnIn := by
  rw [level_native_child_return_check]
  constructor
  · rintro ⟨histogram, returned⟩
    refine ⟨?_, returned⟩
    intro tag
    by_cases inside : tag.1 ≤ parentSize
    · rw [levelFiniteRefinedHistogram, levelLiftFiniteChildHistogram, dite_eq_left inside, dite_eq_left inside]
      exact histogram _
    · rw [levelFiniteRefinedHistogram, levelLiftFiniteChildHistogram, dite_eq_right inside, dite_eq_right inside]
  · rintro ⟨histogram, returned⟩
    refine ⟨?_, returned⟩
    intro tag
    have same := histogram (tag.1.val, tag.2)
    rw [level_finite_refined_histogram_at, levelLiftFiniteChildHistogram,
      dite_eq_left (Nat.le_of_lt_succ tag.1.isLt)] at same
    exact same

def levelRefinedNativeChildReturnMarginal (parentSize mu chi : Nat) (parentReturn : Bool)
    (wanted : LevelBoundedDegreeShot parentSize → Nat) (returnIn : Nat) : Nat :=
  levelRefinedNativeMarginal parentSize mu chi parentReturn (levelNativeChildReturnCheck parentSize chi wanted returnIn)

end ReducibleFlow.Formal


module
public import LevelSingletonMarkedGraphs

@[expose] public section

/-! The exact original singleton source has the full zero key. Native G
therefore has one unit coefficient and zero at every other complete key. -/
namespace ReducibleFlow.Formal

open Classical

theorem level_numeric_singleton_key_selection (key : LevelFiniteRefinedKey 0 0) :
    levelActualRefinedKeySelection (levelNumericInputListing 0 0 0 false)
      (levelNumericInputEntry 0 0 0 false) LevelNumericInputChild none
      (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key)
      (fun _ _ => False) ↔ key = levelFiniteRefinedKeyZero 0 0 := by
  let listing := levelNumericInputListing 0 0 0 false
  have degree : bipartiteOutDegree listing (fun _ _ => False) (levelNumericInputEntry 0 0 0 false) = 0 :=
    (selection_size_zero_iff_absent listing (fun _ => False)).mpr (fun _ hit => hit)
  have shot : levelActualReturnShot (fun _ _ : LevelNumericInputVertex 0 0 0 false => False) none
      (levelNumericInputEntry 0 0 0 false) = false := by
    simp [levelActualReturnShot]
  have histogram : ∀ tag, levelActualChildKeyHistogram listing (fun _ _ => False) none LevelNumericInputChild tag = 0 := by
    intro tag
    have bound := level_actual_child_histogram_bound listing (fun _ _ => False) none LevelNumericInputChild tag
    rw [level_numeric_input_child_count] at bound
    omega
  change (bipartiteOutDegree listing (fun _ _ => False) (levelNumericInputEntry 0 0 0 false),
      levelActualReturnShot (fun _ _ => False) none (levelNumericInputEntry 0 0 0 false)) = levelFiniteRefinedEntry key ∧
    (∀ tag, levelActualChildKeyHistogram listing (fun _ _ => False) none LevelNumericInputChild tag = levelFiniteRefinedHistogram key tag) ∧
    0 = levelFiniteRefinedReturn key ↔ _
  rw [degree, shot]
  constructor
  · rintro ⟨entry, _, returned⟩
    apply level_finite_refined_key_lift_injective key (levelFiniteRefinedKeyZero 0 0)
    · exact entry.symm
    · intro tag
      simp [levelFiniteRefinedHistogram, levelFiniteRefinedKeyZero]
    · exact returned.symm
  · intro same
    subst key
    refine ⟨rfl, ?_, rfl⟩
    intro tag
    rw [histogram tag]
    simp [levelFiniteRefinedHistogram, levelFiniteRefinedKeyZero]

theorem level_refined_native_base_coefficient (key : LevelFiniteRefinedKey 0 0) :
    levelRefinedNativeCoefficient 0 0 0 false key =
      if key = levelFiniteRefinedKeyZero 0 0 then 1 else 0 := by
  rw [level_refined_native_coefficient_correct, levelNumericMarkedCoefficient, ite_eq_left (by decide)]
  have counted := level_singleton_marked_selected_count (levelNumericInputListing 0 0 0 false)
    (levelNumericInputEntry 0 0 0 false) (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    level_numeric_singleton_vertex level_numeric_singleton_seed_absent
    (fun graph => levelActualRefinedKeySelection (levelNumericInputListing 0 0 0 false)
      (levelNumericInputEntry 0 0 0 false) LevelNumericInputChild none
      (levelFiniteRefinedEntry key) (levelFiniteRefinedHistogram key) (levelFiniteRefinedReturn key) graph.val)
  by_cases zero : key = levelFiniteRefinedKeyZero 0 0
  · rw [ite_eq_left zero]
    exact counted.trans (ite_eq_left ((level_numeric_singleton_key_selection key).mpr zero))
  · rw [ite_eq_right zero]
    exact counted.trans (ite_eq_right (fun selected => zero ((level_numeric_singleton_key_selection key).mp selected)))

theorem level_refined_native_base_one :
    levelRefinedNativeCoefficient 0 0 0 false (levelFiniteRefinedKeyZero 0 0) = 1 := by
  rw [level_refined_native_base_coefficient, ite_eq_left rfl]

theorem level_refined_native_base_zero (key : LevelFiniteRefinedKey 0 0)
    (other : key ≠ levelFiniteRefinedKeyZero 0 0) :
    levelRefinedNativeCoefficient 0 0 0 false key = 0 := by
  rw [level_refined_native_base_coefficient, ite_eq_right other]

end ReducibleFlow.Formal


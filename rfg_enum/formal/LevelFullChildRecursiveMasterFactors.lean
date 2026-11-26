module
public import LevelFullChildHistogramCoordinateLabels

@[expose] public section

/-! Unsupported relative degree cells are zero at every numeric input.
The recursive master factors therefore use the exact FULL child G table
through the lossless supported-key maps, with no assumed code correctness. -/
namespace ReducibleFlow.Formal

theorem level_refined_native_relative_full_degree_unsupported (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (unsupported : ¬ LevelRelativeChildFullDegreeSupport key) :
    levelRefinedNativeCoefficient parentSize mu chi parentReturn key = 0 := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [level_refined_native_coefficient_correct, levelNumericMarkedCoefficient, ite_eq_left guard]
    apply cardinality_empty
    intro graph
    apply unsupported
    intro tag outside
    have full := level_loopless_full_child_histogram_support (levelNumericInputListing parentSize mu chi parentReturn)
      graph.val.val graph.val.property.loopless (levelNumericInputReturn parentSize mu chi parentReturn)
      LevelNumericInputChild (tag.1.val + bitValue tag.2, tag.2) (by
        rw [level_numeric_input_parent_size parentSize mu chi parentReturn guard]
        exact outside)
    rw [level_actual_full_child_histogram_relative _ _ _ _ _ (by
      change bitValue tag.2 ≤ tag.1.val + bitValue tag.2
      omega)] at full
    simp only [Nat.add_sub_cancel_right] at full
    have selected := graph.property.2.1 (tag.1.val, tag.2)
    rw [level_finite_refined_histogram_at] at selected
    exact selected.symm.trans full
  · exact level_refined_native_coefficient_invalid parentSize mu chi parentReturn key guard

theorem level_refined_native_full_relative_supported_coefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (supported : LevelRelativeChildFullDegreeSupport key) :
    levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn (levelFiniteFullReturnCoordinateKey key) =
      levelRefinedNativeCoefficient parentSize mu chi parentReturn key := by
  classical
  rw [levelRefinedNativeFullReturnCoordinateCoefficient, levelRefinedNativeMarginal]
  have cells : ∀ candidate : LevelFiniteRefinedKey parentSize chi,
      (if levelNativeFullReturnCoordinateKeyCheck parentSize chi (levelFiniteFullReturnCoordinateKey key) candidate then
        levelRefinedNativeCoefficient parentSize mu chi parentReturn candidate else 0) =
      (if candidate = key then levelRefinedNativeCoefficient parentSize mu chi parentReturn key else 0) := by
    intro candidate
    by_cases candidateSupported : LevelRelativeChildFullDegreeSupport candidate
    · by_cases chosen : levelNativeFullReturnCoordinateKeyCheck parentSize chi (levelFiniteFullReturnCoordinateKey key) candidate = true
      · have images := (level_native_full_return_coordinate_key_check parentSize chi _ candidate).mp chosen
        have same := congrArg levelFiniteRelativeReturnCoordinateKey images
        rw [level_relative_full_histogram_roundtrip candidate candidateSupported,
          level_relative_full_histogram_roundtrip key supported] at same
        rw [ite_eq_left chosen, ite_eq_left same, same]
      · have different : candidate ≠ key := by
          intro same
          subst candidate
          exact chosen ((level_native_full_return_coordinate_key_check parentSize chi _ key).mpr rfl)
        rw [ite_eq_right chosen, ite_eq_right different]
    · have different : candidate ≠ key := fun same => candidateSupported (same.symm ▸ supported)
      rw [level_refined_native_relative_full_degree_unsupported parentSize mu chi parentReturn candidate candidateSupported,
        ite_eq_right different]
      cases levelNativeFullReturnCoordinateKeyCheck parentSize chi (levelFiniteFullReturnCoordinateKey key) candidate <;> rfl
  calc
    _ = ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
        (fun candidate => if candidate = key then levelRefinedNativeCoefficient parentSize mu chi parentReturn key else 0)).sum := by
          apply congrArg List.sum
          exact List.map_congr_left (fun candidate _ => cells candidate)
    _ = _ := sum_map_single_weight (levelFiniteRefinedKeyExecutableListing parentSize chi).nodup key
      ((levelFiniteRefinedKeyExecutableListing parentSize chi).complete key) _

def levelFullKeyNativeRecursiveFactor (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if levelRelativeChildFullDegreeSupportCheck key then
    levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn (levelFiniteFullReturnCoordinateKey key)
  else 0

theorem level_full_key_native_recursive_factor_correct (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) :
    levelFullKeyNativeRecursiveFactor parentSize mu chi parentReturn key = levelRefinedNativeCoefficient parentSize mu chi parentReturn key := by
  by_cases checked : levelRelativeChildFullDegreeSupportCheck key = true
  · rw [levelFullKeyNativeRecursiveFactor, ite_eq_left checked]
    exact level_refined_native_full_relative_supported_coefficient parentSize mu chi parentReturn key
      ((level_relative_child_full_degree_support_check key).mp checked)
  · have unsupported : ¬ LevelRelativeChildFullDegreeSupport key :=
      fun supported => checked ((level_relative_child_full_degree_support_check key).mpr supported)
    rw [levelFullKeyNativeRecursiveFactor, ite_eq_right checked,
      level_refined_native_relative_full_degree_unsupported parentSize mu chi parentReturn key unsupported]

def levelFullKeyNativeRecursiveCoefficients (parentSize : Nat) :
    ∀ c : Fin (parentSize + 1), ∀ word : LevelSlotSignatureWord parentSize c.val,
      ∀ i, LevelSlotRecursiveKey (word.val i).val → Nat :=
  fun _ word i key => levelFullKeyNativeRecursiveFactor ((word.val i).val.size - 1)
    (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
    (word.val i).val.absorbed key

theorem level_full_key_native_recursive_coefficients_correct (parentSize : Nat) :
    levelFullKeyNativeRecursiveCoefficients parentSize =
      (fun _ word i key => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
        (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
        (word.val i).val.absorbed key) := by
  funext c word i key
  exact level_full_key_native_recursive_factor_correct _ _ _ _ key

def levelCorrectedFullKeyRecursiveMasterCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map (fun key =>
      if levelNativeFullReturnCoordinateKeyCheck parentSize chi target key then
        levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn key
          (levelFullKeyNativeRecursiveCoefficients parentSize)
      else 0)).sum
  else 0

theorem level_corrected_full_key_recursive_master_evaluator (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) :
    levelCorrectedFullKeyRecursiveMasterCoefficient parentSize mu chi parentReturn target =
      levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn target := by
  rw [levelCorrectedFullKeyRecursiveMasterCoefficient, level_full_key_native_recursive_coefficients_correct]
  exact (level_corrected_full_native_master_evaluator parentSize mu chi parentReturn target).symm

universe u
variable {V : Type u}

theorem level_closed_tables_full_key_recursive_master_source (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelFullReturnCoordinateInputSelection listing h children ret target)⟩ =
        levelCorrectedFullKeyRecursiveMasterCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome target :=
  (level_full_return_coordinate_input_native_count listing colors target).trans
    (level_corrected_full_key_recursive_master_evaluator _ _ _ _ target).symm

end ReducibleFlow.Formal


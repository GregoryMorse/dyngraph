module
public import LevelFullReturnCoordinateTables

@[expose] public section

/-! The corrected FULL-key master is the complete cone/signature/key/own
outer program, projected by every FULL getter. Its recursive factors are
the exact original graph counts; the native implementation evaluates them. -/
namespace ReducibleFlow.Formal

def levelCorrectedFullNativeMasterCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map (fun key =>
      if levelNativeFullReturnCoordinateKeyCheck parentSize chi target key then
        levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn key
          (fun _ word i recursiveKey => levelRefinedNativeCoefficient ((word.val i).val.size - 1)
            (levelSlotRecursiveMarkBudget (word.val i).val) (levelSlotRecursiveChildBudget (word.val i).val)
            (word.val i).val.absorbed recursiveKey)
      else 0)).sum
  else 0

noncomputable def levelCorrectedFullOriginalMasterCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map (fun key =>
      if levelNativeFullReturnCoordinateKeyCheck parentSize chi target key then
        levelSlotRecursiveCompleteOuterCoefficient parentSize mu chi parentReturn key
          (fun _ word => levelSlotCanonicalRecursiveCoefficients (fun i => (word.val i).val))
      else 0)).sum
  else 0

theorem level_corrected_full_native_master_evaluator (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) :
    levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn target =
      levelCorrectedFullNativeMasterCoefficient parentSize mu chi parentReturn target := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [levelCorrectedFullNativeMasterCoefficient, ite_eq_left guard,
      levelRefinedNativeFullReturnCoordinateCoefficient, levelRefinedNativeMarginal]
    apply congrArg List.sum
    apply List.map_congr_left
    intro key _
    cases levelNativeFullReturnCoordinateKeyCheck parentSize chi target key with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [level_refined_native_coefficient_unfold, ite_eq_left guard]
  · rw [level_refined_native_full_return_coordinate_invalid parentSize mu chi parentReturn target guard,
      levelCorrectedFullNativeMasterCoefficient, ite_eq_right guard]

theorem level_corrected_full_original_master_evaluator (parentSize mu chi : Nat) (parentReturn : Bool)
    (target : LevelFiniteRefinedKey parentSize chi) :
    levelRefinedNativeFullReturnCoordinateCoefficient parentSize mu chi parentReturn target =
      levelCorrectedFullOriginalMasterCoefficient parentSize mu chi parentReturn target := by
  by_cases guard : mu + chi + bitValue parentReturn ≤ parentSize
  · rw [levelCorrectedFullOriginalMasterCoefficient, ite_eq_left guard,
      levelRefinedNativeFullReturnCoordinateCoefficient, levelRefinedNativeMarginal]
    apply congrArg List.sum
    apply List.map_congr_left
    intro key _
    cases levelNativeFullReturnCoordinateKeyCheck parentSize chi target key with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [level_refined_native_coefficient_correct, level_numeric_marked_coefficient_master, ite_eq_left guard]
  · rw [level_refined_native_full_return_coordinate_invalid parentSize mu chi parentReturn target guard,
      levelCorrectedFullOriginalMasterCoefficient, ite_eq_right guard]

universe u
variable {V : Type u}

theorem level_closed_tables_full_master_source (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelFullReturnCoordinateInputSelection listing h children ret target)⟩ =
        levelCorrectedFullOriginalMasterCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome target :=
  (level_full_return_coordinate_input_native_count listing colors target).trans
    (level_corrected_full_original_master_evaluator _ _ _ _ target)

theorem level_closed_tables_full_master_native_source (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (target : LevelFiniteRefinedKey (listing.elements.length - 1) (selectionSize listing.elements children)) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret)
      (LevelFullReturnCoordinateInputSelection listing h children ret target)⟩ =
        levelCorrectedFullNativeMasterCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
          (selectionSize listing.elements children) ret.isSome target :=
  (level_full_return_coordinate_input_native_count listing colors target).trans
    (level_corrected_full_native_master_evaluator _ _ _ _ target)

theorem level_closed_tables_return_coordinate_interfaces (listing : FiniteListing V) {h r : V}
    {marks children : V → Prop} (colors : LevelSlotColorSpec h marks children (some r))
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    (word : LevelChildDegreeWord (listing.elements.length - 1) (selectionSize listing.elements children)) (returnIn : Nat) :
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
      (LevelNonReturnNamedChildInputSelection listing indexing (some r) false word returnIn)⟩ =
        levelPaperReturnNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word returnIn) ∧
    (finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) (some r))
      (LevelNonReturnNamedChildInputSelection listing indexing (some r) true word returnIn)⟩ =
        levelTowerReturnNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements children)
          (selectionSize listing.elements marks) word returnIn) :=
  ⟨level_paper_return_input_native_count listing colors indexing word returnIn,
    level_tower_return_input_native_count listing colors indexing word returnIn⟩

end ReducibleFlow.Formal


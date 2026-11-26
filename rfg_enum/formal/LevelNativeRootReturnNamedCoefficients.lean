module
public import LevelNativeNamedChildSource

@[expose] public section

/-! Genuine R(m,J,sigma) and M(m,J,sigma) coefficients on the ORIGINAL
named per-child getters, including root degree-only keys and literal q. -/
namespace ReducibleFlow.Formal

def LevelCanonicalRootChildDegreeSelection (parentSize mu chi : Nat)
    (degrees : Fin chi → Fin (parentSize + 1)) (graph : LevelCanonicalChildWordGraph parentSize mu chi false) : Prop :=
  ∀ child, bipartiteOutDegree (levelNumericInputListing parentSize mu chi false) graph.val
    (levelNumericChildVertex parentSize mu chi false child) = (degrees child).val

theorem level_canonical_root_child_degree_selection (parentSize mu chi : Nat)
    (degrees : Fin chi → Fin (parentSize + 1)) (graph : LevelCanonicalChildWordGraph parentSize mu chi false) :
    LevelCanonicalRootChildDegreeSelection parentSize mu chi degrees graph ↔
      LevelCanonicalNamedChildSelection parentSize mu chi false (fun child => (degrees child, false)) 0 graph := by
  constructor
  · intro selected
    refine ⟨?_, rfl⟩
    intro child
    apply Prod.ext
    · exact selected child
    · simp [levelActualReturnShot, levelNumericInputReturn]
  · rintro ⟨keys, _⟩
    intro child
    exact congrArg (fun key : Nat × Bool => key.1) (keys child)

def levelCanonicalRootDegreeGetterLabels (parentSize mu chi : Nat) (degrees : Fin chi → Fin (parentSize + 1)) :
    LabelIso {graph : LevelCanonicalChildWordGraph parentSize mu chi false //
      LevelCanonicalRootChildDegreeSelection parentSize mu chi degrees graph}
      {graph : LevelCanonicalChildWordGraph parentSize mu chi false //
        LevelCanonicalNamedChildSelection parentSize mu chi false (fun child => (degrees child, false)) 0 graph} where
  forward := fun graph => ⟨graph.val, (level_canonical_root_child_degree_selection parentSize mu chi degrees graph.val).mp graph.property⟩
  backward := fun graph => ⟨graph.val, (level_canonical_root_child_degree_selection parentSize mu chi degrees graph.val).mpr graph.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

def levelRootNativeTableCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) : Nat :=
  if vertices = 0 then 0 else levelRefinedNativeNamedChildCoefficient (vertices - 1) marks children false
    (fun child => (degrees child, false)) 0

def levelReturnNativeTableCoefficient (vertices children marks : Nat)
    (word : LevelChildDegreeWord vertices children) (returnIn : Nat) : Nat :=
  levelRefinedNativeNamedChildCoefficient vertices marks children true word returnIn

theorem level_root_native_named_source_count (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) (nonempty : vertices ≠ 0) (guard : marks + children ≤ vertices - 1) :
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing (vertices - 1) marks children false)
        (levelNumericInputEntry (vertices - 1) marks children false)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn (vertices - 1) marks children false))
      (LevelCanonicalRootChildDegreeSelection (vertices - 1) marks children degrees)⟩ =
        levelRootNativeTableCoefficient vertices children marks degrees := by
  let labels := levelCanonicalRootDegreeGetterLabels (vertices - 1) marks children degrees
  have counted := cardinality_bijection
    ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing (vertices - 1) marks children false)
        (levelNumericInputEntry (vertices - 1) marks children false)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn (vertices - 1) marks children false))
      (LevelCanonicalRootChildDegreeSelection (vertices - 1) marks children degrees)⟩
    ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing (vertices - 1) marks children false)
        (levelNumericInputEntry (vertices - 1) marks children false)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn (vertices - 1) marks children false))
      (LevelCanonicalNamedChildSelection (vertices - 1) marks children false (fun child => (degrees child, false)) 0)⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  rw [levelRootNativeTableCoefficient, ite_eq_right nonempty]
  exact counted.trans (level_native_named_child_source_count (vertices - 1) marks children false
    (by simp only [bitValue, Nat.add_zero]; exact guard) (fun child => (degrees child, false)) 0)

theorem level_return_native_named_source_count (vertices children marks : Nat)
    (word : LevelChildDegreeWord vertices children) (returnIn : Nat) (guard : marks + children + 1 ≤ vertices) :
    finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing (levelNumericInputListing vertices marks children true)
        (levelNumericInputEntry vertices marks children true)
        (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
        (levelNumericInputReturn vertices marks children true))
      (LevelCanonicalNamedChildSelection vertices marks children true word returnIn)⟩ =
        levelReturnNativeTableCoefficient vertices children marks word returnIn :=
  level_native_named_child_source_count vertices marks children true guard word returnIn

theorem level_root_native_table_empty (children marks : Nat) (degrees : Fin children → Fin 1) :
    levelRootNativeTableCoefficient 0 children marks degrees = 0 := by
  rw [levelRootNativeTableCoefficient, ite_eq_left rfl]

theorem level_root_native_table_invalid (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices - 1 + 1)) (outside : vertices - 1 < marks + children) :
    levelRootNativeTableCoefficient vertices children marks degrees = 0 := by
  unfold levelRootNativeTableCoefficient
  by_cases empty : vertices = 0
  · exact ite_eq_left empty
  · rw [ite_eq_right empty]
    exact level_refined_native_named_child_invalid (vertices - 1) marks children false _ 0 (by simp only [bitValue]; omega)

theorem level_return_native_table_invalid (vertices children marks : Nat)
    (word : LevelChildDegreeWord vertices children) (returnIn : Nat) (outside : vertices < marks + children + 1) :
    levelReturnNativeTableCoefficient vertices children marks word returnIn = 0 :=
  level_refined_native_named_child_invalid vertices marks children true word returnIn (by simp only [bitValue]; omega)

end ReducibleFlow.Formal


module
public import LevelChildHistogramReturnShots

@[expose] public section

/-! The Python G coordinate retains FULL root degree, NONRETURN child
histogram and qbar. Supported FULL Q is restored without information loss. -/
namespace ReducibleFlow.Formal

def levelFiniteRefinedTrackedReturnShots {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Nat :=
  bitValue key.1.2 + levelFiniteRefinedChildReturnShots key

abbrev LevelFiniteRefinedFullReturnSupport {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Prop :=
  levelFiniteRefinedTrackedReturnShots key ≤ key.2.2.val

abbrev LevelFiniteRefinedReducedReturnSupport {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) : Prop :=
  key.2.2.val + levelFiniteRefinedTrackedReturnShots key ≤ parentSize

def levelFiniteRefinedReducedReturnKey {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    LevelFiniteRefinedKey parentSize chi :=
  (key.1, key.2.1, ⟨key.2.2.val - levelFiniteRefinedTrackedReturnShots key,
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) key.2.2.isLt⟩)

def levelFiniteRefinedRestoredReturnKey {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFiniteRefinedReducedReturnSupport key) : LevelFiniteRefinedKey parentSize chi :=
  (key.1, key.2.1, ⟨key.2.2.val + levelFiniteRefinedTrackedReturnShots key, Nat.lt_succ_of_le supported⟩)

theorem level_finite_refined_reduce_tracked_shots {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi) :
    levelFiniteRefinedTrackedReturnShots (levelFiniteRefinedReducedReturnKey key) = levelFiniteRefinedTrackedReturnShots key := rfl

theorem level_finite_refined_restore_tracked_shots {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFiniteRefinedReducedReturnSupport key) :
    levelFiniteRefinedTrackedReturnShots (levelFiniteRefinedRestoredReturnKey key supported) = levelFiniteRefinedTrackedReturnShots key := rfl

theorem level_finite_refined_reduce_return_support {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFiniteRefinedFullReturnSupport key) :
    LevelFiniteRefinedReducedReturnSupport (levelFiniteRefinedReducedReturnKey key) := by
  change key.2.2.val - levelFiniteRefinedTrackedReturnShots key + levelFiniteRefinedTrackedReturnShots key ≤ parentSize
  rw [Nat.sub_add_cancel supported]
  exact Nat.le_of_lt_succ key.2.2.isLt

theorem level_finite_refined_restore_return_support {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFiniteRefinedReducedReturnSupport key) :
    LevelFiniteRefinedFullReturnSupport (levelFiniteRefinedRestoredReturnKey key supported) := by
  change levelFiniteRefinedTrackedReturnShots key ≤ key.2.2.val + levelFiniteRefinedTrackedReturnShots key
  omega

theorem level_finite_refined_reduce_restore_return {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFiniteRefinedReducedReturnSupport key) :
    levelFiniteRefinedReducedReturnKey (levelFiniteRefinedRestoredReturnKey key supported) = key := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Fin.ext (Nat.add_sub_cancel_right _ _)

theorem level_finite_refined_restore_reduce_return {parentSize chi : Nat} (key : LevelFiniteRefinedKey parentSize chi)
    (supported : LevelFiniteRefinedFullReturnSupport key) :
    levelFiniteRefinedRestoredReturnKey (levelFiniteRefinedReducedReturnKey key)
      (level_finite_refined_reduce_return_support key supported) = key := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · exact Fin.ext (Nat.sub_add_cancel supported)

def levelRefinedNativeReducedReturnCoefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) : Nat :=
  if supported : LevelFiniteRefinedReducedReturnSupport key then
    levelRefinedNativeCoefficient parentSize mu chi parentReturn (levelFiniteRefinedRestoredReturnKey key supported)
  else 0

theorem level_refined_native_reduced_return_supported (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (supported : LevelFiniteRefinedReducedReturnSupport key) :
    levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn key =
      levelRefinedNativeCoefficient parentSize mu chi parentReturn (levelFiniteRefinedRestoredReturnKey key supported) := by
  rw [levelRefinedNativeReducedReturnCoefficient, dite_eq_left supported]

theorem level_refined_native_reduced_return_unsupported (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (unsupported : ¬ LevelFiniteRefinedReducedReturnSupport key) :
    levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn key = 0 := by
  rw [levelRefinedNativeReducedReturnCoefficient, dite_eq_right unsupported]

theorem level_refined_native_full_return_reduce_coefficient (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (supported : LevelFiniteRefinedFullReturnSupport key) :
    levelRefinedNativeReducedReturnCoefficient parentSize mu chi parentReturn (levelFiniteRefinedReducedReturnKey key) =
      levelRefinedNativeCoefficient parentSize mu chi parentReturn key := by
  rw [level_refined_native_reduced_return_supported parentSize mu chi parentReturn _
    (level_finite_refined_reduce_return_support key supported), level_finite_refined_restore_reduce_return key supported]

universe u
variable {V : Type u}

theorem level_actual_finite_refined_full_return_support (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelFiniteRefinedFullReturnSupport (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless) := by
  unfold LevelFiniteRefinedFullReturnSupport levelFiniteRefinedTrackedReturnShots
  rw [level_actual_finite_refined_child_return_shots listing h indexing graph]
  change bitValue (levelActualReturnShot graph.val ret h) + levelIndexedChildReturnShots listing indexing graph.val ret ≤
    levelActualReturnInDegree listing graph.val ret
  have partition := level_actual_full_reduced_return_partition listing h nonroot indexing graph.val ret
  omega

theorem level_actual_finite_refined_reduced_return_getter (listing : FiniteListing V) (h : V) {children : V → Prop}
    (nonroot : ¬ children h)
    (indexing : LabelIso (Fin (selectionSize listing.elements children)) {vertex : V // children vertex})
    {seeds : V → Prop} {ret : Option V} (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelFiniteRefinedReturn (levelFiniteRefinedReducedReturnKey
      (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)) =
        levelActualReducedReturnInDegree listing h children graph.val ret := by
  change levelActualReturnInDegree listing graph.val ret -
    (bitValue (levelActualReturnShot graph.val ret h) +
      levelFiniteRefinedChildReturnShots (levelActualFiniteRefinedKey listing h children ret graph.val graph.property.loopless)) = _
  rw [level_actual_finite_refined_child_return_shots listing h indexing graph]
  have partition := level_actual_full_reduced_return_partition listing h nonroot indexing graph.val ret
  omega

end ReducibleFlow.Formal


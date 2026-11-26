module
public import SelfcoreMSourceExpandedCarrier

@[expose] public section

/-! Actual source-pinned counted M producer, with the guard transported from
its unchanged FULL physical key. Actual raw incidence cells are preserved. -/
namespace ReducibleFlow.Formal
open Classical
public theorem sourceShotKey {Q : Type} (vertices : FiniteListing Q)
    (E : Q → Q → Prop) (child r : Q) :
    bitValue (levelActualReturnShot E (some r) child)=(flatMarkedPhysicalMSourceKey vertices E child r).2.1 := by
  change bitValue (decide (∃ x, some r=some x ∧ E child x))=bitValue (decide (E child r))
  simp

section
variable {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
    (returnNotChild : r≠child) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeIsGraph Q h child r) (returned : SelfcoreTowerReturnGraph C point)
    (d : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1,
        bitValue (levelActualReturnShot primitive.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true)

    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d))

public noncomputable abbrev portPrivate_SelfcoreMSourcePinnedActualProducer_arity :=
  (subtypeListing targets (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3
public noncomputable abbrev pinned :=
  selfcoreMSourcePinnedFinPrimitive targets h child r childDifferent returnDifferent returnNotChild primitive

include accepted in
theorem selfcore_M_source_pinned_actual_reverse_guard :
    standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets))
          (pinned h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩).1,
        bitValue (levelActualReturnShot (pinned h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val
          (some ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩) ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩)],
        (flatMarkedPhysicalMSourceKey (finListing (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets))
          (pinned h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩).2.2)::previous)
      (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
        (fun a => (assignment a).val<d))=true := by
  have key := selfcore_M_source_pinned_Fin_FULL_physical_key_exact targets h child r childDifferent returnDifferent returnNotChild primitive
  have oldShot := sourceShotKey targets primitive.val.val.val child r
  have newShot := sourceShotKey (finListing (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets))
    (pinned h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val
    ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩
  rw [oldShot] at accepted
  rw [newShot,← key]
  exact accepted

noncomputable def selfcoreMSourcePinnedActualReturnStep :=
  selfcoreIndependentCountedReturnStep
    (⟨0,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ : Fin (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets)) ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (finListing (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets)) body point
    (pinned h child r childDifferent returnDifferent returnNotChild targets primitive) returned d assignment previous
    (selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted)
    ((selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix)

theorem selfcore_M_source_pinned_actual_return_ALL_raw_incidence_cells
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2) :
  let pinnedChild : Fin (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets) := ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩
  let pinnedReturn : Fin (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets) := ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩
  let targetCoordinate := (selfcoreMSourceTargetCoordinates targets h child r childDifferent returnDifferent returnNotChild primitive).forward target
  let nativeTarget := (selfcorePrimitiveMOutgoingTargetLabels (finListing (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets))
    (pinned h child r childDifferent returnDifferent returnNotChild targets primitive).val.val.val pinnedChild pinnedReturn).forward targetCoordinate
  let sourcePoint : {a : SelfcoreNativeOneChildCarrier (Fin (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets)) pinnedChild C // a≠selfcoreNativeOneChildEntry pinnedChild point pinnedReturn} :=
    ⟨.inr source.val,by
      have different : pinnedReturn≠pinnedChild := by intro same; have v := congrArg Fin.val same; simp [pinnedReturn,pinnedChild] at v
      rw [selfcoreNativeOneChildEntry,dite_eq_right different]
      intro same; cases same⟩
  let targetPoint : {a : SelfcoreNativeOneChildCarrier (Fin (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets)) pinnedChild C // a≠selfcoreNativeOneChildEntry pinnedChild point pinnedReturn} :=
    ⟨selfcoreNativeOneChildEntry pinnedChild point nativeTarget.val,by
      intro same
      have equal : nativeTarget.val=pinnedReturn :=
        (selfcore_native_one_child_ALL_entries_exact pinnedChild point nativeTarget.val).symm.trans
          ((congrArg (selfcoreNativeOneChildLabel pinnedChild) same).trans
            (selfcore_native_one_child_ALL_entries_exact pinnedChild point pinnedReturn))
      exact nativeTarget.property.2 (congrArg some equal.symm)⟩
  (selfcoreMSourcePinnedActualReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
    (some sourcePoint) (some targetPoint) ↔ matrix.val source target := by
  have physical := selfcore_independent_counted_M_ALL_raw_matrix_returned_body_cells_exact
    (⟨0,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ : Fin (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets)) ⟨1,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩ ⟨2,by (try dsimp only [portPrivate_SelfcoreMSourcePinnedActualProducer_arity]); omega⟩
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (finListing (portPrivate_SelfcoreMSourcePinnedActualProducer_arity h child r targets)) body point
    (pinned h child r childDifferent returnDifferent returnNotChild targets primitive) returned d assignment previous
    (selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted)
    ((selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix)
    source ((selfcoreMSourceTargetCoordinates targets h child r childDifferent returnDifferent returnNotChild primitive).forward target)
  exact physical.trans (selfcore_M_source_pinned_incidence_ALL_child_target_cells targets h child r childDifferent returnDifferent returnNotChild primitive _ matrix source target)

end
end ReducibleFlow.Formal


module
public import SelfcoreLiteralNativeEarliestShotPeeling

@[expose] public section

/-! Physical tagged-shooter coordinates and exact assignment values at the
actual next native boundary. No histogram/minimum equality is assumed. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_counted_M_retained_shooter_labels_original_vertex_exact
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
    (a : {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inr a)).val.val=Sum.inr a.val.val := rfl

theorem selfcore_counted_M_current_shooter_labels_original_vertex_exact
    {Q C : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
    (q : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1) :
    ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inl q)).val.val=
      selfcoreNativeOneChildEntry child point
        ((selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).forward q).val := rfl

noncomputable def selfcoreLiteralMNextTaggedShooterLabels
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  LabelIso (Sum (Fin (selfcoreLiteralMLevelKey level).1)
      {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}) {a : next.carrier // next.returned.graph.val (some a) none} := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  exact selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val

theorem selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) (source : Sum (Fin (selfcoreLiteralMLevelKey level).1)
      {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  next.assignment ((selfcoreLiteralMNextTaggedShooterLabels level remaining state choice).forward source)=
    Sum.elim choice.fst (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment) source := by
  let labels := selfcoreLiteralMNextTaggedShooterLabels level remaining state choice
  change Sum.elim choice.fst (selfcorePhysicalReverseRetainedAssignment (remaining.length+1) state.assignment)
      (labels.backward (labels.forward source))=_
  rw [labels.left_inverse]

theorem selfcore_literal_M_retained_ORIGINAL_physical_shooter_tag_value_exact
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (a : {a : {a : state.carrier // state.returned.graph.val (some a) none} // (state.assignment a).val<remaining.length+1}) :
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  (next.assignment ⟨embed a.val.val,
    (selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit level remaining state choice a.val).1.mpr a.property⟩).val=
    (state.assignment a.val).val := by
  let h : Fin (level.size+3) := ⟨0,by omega⟩
  let child : Fin (level.size+3) := ⟨1,by omega⟩
  let r : Fin (level.size+3) := ⟨2,by omega⟩
  have childDifferent : child≠h := by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega
  have returnDifferent : h≠r := by intro same; have values := congrArg Fin.val same; change 0=2 at values; omega
  have returnNotChild : r≠child := by intro same; have values := congrArg Fin.val same; change 2=1 at values; omega
  have accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        bitValue (levelActualReturnShot level.graph.val.val.val (some r) child)],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame)
      (selectionSize (subtypeListing state.vertices (fun a => state.returned.graph.val (some a) none)).elements
        (fun a => (state.assignment a).val<remaining.length+1))=true := by
    have coordinates := selfcore_primitive_M_source_key_exact_physical_shooter_target_coordinates
      (finListing (level.size+3)) level.graph.val.val.val child r
    have shotKey := congrArg (fun key : StandaloneValidHeaderFMMP2bMKey => key.2.1) coordinates
    have guarded := choice.snd.property
    change standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).1,
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.1],
        (flatMarkedPhysicalMSourceKey (finListing (level.size+3)) level.graph.val.val.val child r).2.2)::remaining.map selfcoreLiteralMLevelFrame) _=true at guarded
    rw [shotKey] at guarded
    exact guarded

  let labels := selfcoreLiteralMNextTaggedShooterLabels level remaining state choice
  have physical := selfcore_counted_M_retained_shooter_labels_original_vertex_exact h child r childDifferent returnDifferent returnNotChild
    (finListing (level.size+3)) state.vertices state.point level.graph state.returned
    (remaining.length+1) state.assignment (remaining.map selfcoreLiteralMLevelFrame) accepted choice.snd.val a
  let next := selfcoreLiteralNativeChainAdvance level remaining state choice
  let embed := selfcoreLiteralNativeChainOldEmbedding level remaining state choice
  let row : {a : next.carrier // next.returned.graph.val (some a) none} := ⟨embed a.val.val,
    (selfcore_literal_M_actual_source_tag_return_peeling_and_settled_exit level remaining state choice a.val).1.mpr a.property⟩
  have physicalEq : (labels.forward (.inr a)).val=row.val := Subtype.ext physical
  have rowEq : labels.forward (.inr a)=row := Subtype.ext physicalEq
  change (next.assignment row).val=(state.assignment a.val).val
  rw [← rowEq,selfcore_literal_M_ALL_actual_next_tagged_shooter_assignments]
  rfl

end ReducibleFlow.Formal


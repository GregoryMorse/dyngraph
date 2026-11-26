module
public import SelfcoreCountedMChildWholePhysicalIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
section
variable {Q C D : Type} (h child r : Q) (childDifferent : child≠h) (returnDifferent : h≠r)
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
    (newBody : FiniteListing D) (newPoint : D) (newReturn : SelfcoreTowerReturnGraph D newPoint)
    (iso : GraphIso returned.graph.val newReturn.graph.val) (fresh : iso.forward none=none)
    (root : iso.forward (some point)=some newPoint)

noncomputable def selfcoreCountedMChildRetainedLabels :
    LabelIso {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}
      {a : {a : D // newReturn.graph.val (some a) none} // ((selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh) a).val<d} :=
  markedSubtypeLabels (selfcoreReturnIsoShooterLabels iso fresh) _ _ (by
    intro a
    rw [selfcore_counted_M_child_transport_ALL_minimum_tags])

noncomputable def selfcoreCountedMChildSumCodeLabels :
    LabelIso (Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d})
      (Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : D // newReturn.graph.val (some a) none} // ((selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh) a).val<d}) :=
  let rows := selfcoreCountedMChildRetainedLabels point returned d assignment newPoint newReturn iso fresh
  {forward := fun a => match a with | .inl a => .inl a | .inr a => .inr (rows.forward a)
   backward := fun a => match a with | .inl a => .inl a | .inr a => .inr (rows.backward a)
   left_inverse := by intro a; cases a with
     | inl a => rfl
     | inr a => exact congrArg Sum.inr (rows.left_inverse a)
   right_inverse := by intro a; cases a with
     | inl a => rfl
     | inr a => exact congrArg Sum.inr (rows.right_inverse a)}

noncomputable def selfcoreCountedMChildNewShooterLabels :=
  selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh) previous (selfcore_counted_M_child_transport_actual_reverse_guard h child r targets body point primitive returned d assignment previous accepted newBody newPoint newReturn iso fresh) (selfcoreCountedMChildRelabeledMatrix h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh)

include root in
theorem selfcore_counted_M_child_literal_join_ALL_physical_coordinates
    (code : Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward
      (some ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward code).val)=
    some ((selfcoreCountedMChildNewShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).forward
      ((selfcoreCountedMChildSumCodeLabels h child r targets point primitive returned d assignment newPoint newReturn iso fresh).forward code)).val := by
  let oldLabels := selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newLabels := selfcoreCountedMChildNewShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh
  let physical := selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh
  let codes := selfcoreCountedMChildSumCodeLabels h child r targets point primitive returned d assignment newPoint newReturn iso fresh
  cases code with
  | inl current =>
    apply congrArg some
    apply Subtype.ext
    change physical.forward ((oldLabels.forward (.inl current)).val.val)=((newLabels.forward (.inl current)).val.val)
    change physical.forward (selfcoreNativeOneChildEntry child point
      ((selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).forward current).val)=
      selfcoreNativeOneChildEntry child newPoint
        ((selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).forward current).val
    exact selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root _
  | inr retained =>
    apply congrArg some
    apply Subtype.ext
    change physical.forward ((oldLabels.forward (.inr retained)).val.val)=((newLabels.forward (codes.forward (.inr retained))).val.val)
    change Sum.inr ((selfcoreReturnIsoWholeBodyLabels iso fresh).forward retained.val.val)=
      (Sum.inr ((selfcoreReturnIsoShooterLabels iso fresh).forward retained.val).val : SelfcoreNativeOneChildCarrier Q child D)
    exact congrArg Sum.inr (selfcore_return_iso_WHOLE_body_ALL_shooter_coordinates iso fresh retained.val).symm

include root in
theorem selfcore_counted_M_child_literal_join_ALL_shooter_rows
    (code : Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    (selfcoreReturnIsoShooterLabels (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root)
      (selfcore_counted_M_child_WHOLE_returned_fresh h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root)).forward
      ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward code)=
    (selfcoreCountedMChildNewShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).forward
      ((selfcoreCountedMChildSumCodeLabels h child r targets point primitive returned d assignment newPoint newReturn iso fresh).forward code) := by
  have coordinates := selfcore_return_iso_shooter_ALL_forward_physical_coordinates (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root)
    (selfcore_counted_M_child_WHOLE_returned_fresh h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root)
    ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward code)
  have joined := selfcore_counted_M_child_literal_join_ALL_physical_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root code
  exact Subtype.ext (Option.some.inj (coordinates.symm.trans joined))


theorem selfcore_counted_M_child_literal_ALL_joined_minimum_tags
    (current : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1 → Fin d)
    (code : Sum (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      {a : {a : C // returned.graph.val (some a) none} // (assignment a).val<d}) :
    Sum.elim current (selfcorePhysicalReverseRetainedAssignment d (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh))
      ((selfcoreCountedMChildSumCodeLabels h child r targets point primitive returned d assignment newPoint newReturn iso fresh).forward code)=
    Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment) code := by
  cases code with
  | inl a => rfl
  | inr a =>
    apply Fin.ext
    change (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh
      ((selfcoreReturnIsoShooterLabels iso fresh).forward a.val)).val=(assignment a.val).val
    exact congrArg (fun v : Fin (d+1) => v.val)
      (selfcore_counted_M_child_transport_ALL_minimum_tags point returned d assignment newPoint newReturn iso fresh a.val)

include root in
theorem selfcore_counted_M_child_native_ALL_parent_minimum_getters
    (current : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1 → Fin d)
    (source : {a // (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val (some a) none}) :
    Sum.elim current (selfcorePhysicalReverseRetainedAssignment d (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh))
      ((selfcoreCountedMChildNewShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).backward ((selfcoreReturnIsoShooterLabels (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root) (selfcore_counted_M_child_WHOLE_returned_fresh h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root)).forward source))=
    Sum.elim current (selfcorePhysicalReverseRetainedAssignment d assignment)
      ((selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).backward source) := by
  let oldLabels := selfcoreIndependentCountedReturnStepShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newLabels := selfcoreCountedMChildNewShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh
  let rows := selfcoreReturnIsoShooterLabels (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root) (selfcore_counted_M_child_WHOLE_returned_fresh h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root)
  let codes := selfcoreCountedMChildSumCodeLabels h child r targets point primitive returned d assignment newPoint newReturn iso fresh
  let code := oldLabels.backward source
  have joined := selfcore_counted_M_child_literal_join_ALL_shooter_rows h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root code
  change rows.forward (oldLabels.forward code)=newLabels.forward (codes.forward code) at joined
  have recovered : oldLabels.forward code=source := oldLabels.right_inverse source
  rw [recovered] at joined
  change Sum.elim current (selfcorePhysicalReverseRetainedAssignment d (selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh))
      (newLabels.backward (rows.forward source))=_
  rw [joined,newLabels.left_inverse]
  exact selfcore_counted_M_child_literal_ALL_joined_minimum_tags h child r targets point primitive returned d assignment newPoint newReturn iso fresh current code

end
end ReducibleFlow.Formal


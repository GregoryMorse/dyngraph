module
public import SelfcoreCountedACrossFrameChildReturnIso
public import SelfcoreMSourceIncidenceLabels

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
section
variable {Q P C D : Type} (h child : Q) (h2 child2 : P)
  (targets : FiniteListing Q) (targets2 : FiniteListing P)
  (body : FiniteListing C) (body2 : FiniteListing D) (point : C) (point2 : D)
  (primitive : FlatMarkedWholeValidGraph Q h child) (primitive2 : FlatMarkedWholeValidGraph P h2 child2)
  (returned : SelfcoreTowerReturnGraph C point) (returned2 : SelfcoreTowerReturnGraph D point2)
  (different : child≠h) (different2 : child2≠h2)
  (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun a => primitive.val.val child a)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))
  (matrix2 : ExitLiftEdges (Fin (selectionSize targets2.elements (fun a => primitive2.val.val child2 a)))
    {a : D // returned2.graph.val (some a) none} (fun _ => True))
  (iso : GraphIso (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
    (selfcoreIndependentCountedAGraph h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2).val)
  (roots : iso.forward (selfcoreNativeOneChildEntry child point h)=selfcoreNativeOneChildEntry child2 point2 h2)

  (mark : C) (mark2 : D) (marked : iso.forward (.inr mark)=.inr mark2)

include roots marked in
theorem selfcore_counted_A_cross_frame_ALL_actual_entries_exact (q : Q) :
    iso.forward (selfcoreNativeOneChildEntry child point q)=selfcoreNativeOneChildEntry child2 point2
      ((selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots).forward q) := by
  let labels := selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  have role : labels.forward child=child2 := selfcore_counted_A_cross_frame_actual_primitive_child_coordinate h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  by_cases same : q=child
  · subst q
    rw [role]
    simpa only [selfcoreNativeOneChildEntry,dite_true] using
      (selfcore_counted_A_cross_frame_actual_child_entry_coordinate h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked)
  · have neq : labels.forward q≠child2 := fun equal => same (label_iso_injective labels (equal.trans role.symm))
    apply selfcore_native_one_child_ALL_other_cells_are_singletons child2 point2 (labels.forward q) neq
    have coords := selfcore_counted_A_cross_frame_ALL_physical_quotient_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots (selfcoreNativeOneChildEntry child point q)
    rw [selfcore_native_one_child_ALL_entries_exact] at coords
    exact coords.symm

include roots marked in
noncomputable def selfcoreCountedACrossFramePhysicalTargetLabels :
    LabelIso (SelfcoreTowerExitTarget primitive.val.val none child)
      (SelfcoreTowerExitTarget primitive2.val.val none child2) := by
  let labels := selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  let graph := selfcoreCountedACrossFramePrimitiveGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots
  have role : graph.forward child=child2 := selfcore_counted_A_cross_frame_actual_primitive_child_coordinate h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  change (primitive2.val.val child2 (labels.forward a) ∧ none≠some (labels.forward a)) ↔
    primitive.val.val child a ∧ none≠some a
  have arcs : primitive2.val.val child2 (labels.forward a) ↔ primitive.val.val child a :=
    (role ▸ graph.edge_iff child a).symm
  constructor
  · rintro ⟨edge,_⟩
    exact ⟨arcs.mp edge,by intro same; cases same⟩
  · rintro ⟨edge,_⟩
    exact ⟨arcs.mpr edge,by intro same; cases same⟩

include roots marked in
noncomputable def selfcoreCountedACrossFrameTargetCoordinates :
    LabelIso (Fin (selectionSize targets.elements (fun a => primitive.val.val child a)))
      (Fin (selectionSize targets2.elements (fun a => primitive2.val.val child2 a))) :=
  (selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child).trans
    ((selfcoreCountedACrossFramePhysicalTargetLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).trans
      (selfcorePrimitiveAOutgoingTargetLabels targets2 primitive2.val.val child2).symm)

include roots marked in
theorem selfcore_counted_A_cross_frame_ALL_actual_target_coordinates
    (target : Fin (selectionSize targets.elements (fun a => primitive.val.val child a))) :
    ((selfcorePrimitiveAOutgoingTargetLabels targets2 primitive2.val.val child2).forward
      ((selfcoreCountedACrossFrameTargetCoordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward target)).val=
    (selfcoreCountedACrossFrameQuotientLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots).forward
      ((selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child).forward target).val := by
  simp only [selfcoreCountedACrossFrameTargetCoordinates,LabelIso.trans,LabelIso.symm]
  rw [LabelIso.right_inverse]
  rfl

include roots marked in
noncomputable def selfcoreCountedACrossFrameShooterLabels :
    LabelIso {a : C // returned.graph.val (some a) none} {a : D // returned2.graph.val (some a) none} :=
  markedSubtypeLabels
    (selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked)
    _ _ (fun a => (selfcore_counted_A_cross_frame_ALL_actual_return_shooters_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked a).symm)

include roots marked in
theorem selfcore_counted_A_cross_frame_ALL_actual_raw_matrix_cells
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (selectionSize targets.elements (fun a => primitive.val.val child a))) :
    matrix.val source target ↔ matrix2.val
      ((selfcoreCountedACrossFrameShooterLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward source)
      ((selfcoreCountedACrossFrameTargetCoordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward target) := by
  let rows := selfcoreCountedACrossFrameShooterLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  let columns := selfcoreCountedACrossFrameTargetCoordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  let oldTargets := selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child
  let newTargets := selfcorePrimitiveAOutgoingTargetLabels targets2 primitive2.val.val child2
  have first := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets body point primitive returned different matrix source target
  have second := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2 (rows.forward source) (columns.forward target)
  have moved := iso.edge_iff (.inr source.val) (selfcoreNativeOneChildEntry child point (oldTargets.forward target).val)
  rw [selfcore_counted_A_cross_frame_ALL_child_body_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked source.val,
    selfcore_counted_A_cross_frame_ALL_actual_entries_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked] at moved
  have targetsExact := selfcore_counted_A_cross_frame_ALL_actual_target_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked target
  rw [← targetsExact] at moved
  exact first.symm.trans (moved.trans second)

include roots marked in
noncomputable def selfcoreCountedACrossFrameMatrixLabels :=
  (selfcoreMSourceIncidenceTargetLabels
    (selfcoreCountedACrossFrameTargetCoordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked)
    (fun _ : {a : C // returned.graph.val (some a) none} => True)).trans
    (selfcoreCountedAChildMatrixLabels
      (selfcoreCountedACrossFrameShooterLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked))

include roots marked in
theorem selfcore_counted_A_cross_frame_ENTIRE_actual_raw_matrix_recovered :
    (selfcoreCountedACrossFrameMatrixLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward matrix=matrix2 := by
  let rows := selfcoreCountedACrossFrameShooterLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  let columns := selfcoreCountedACrossFrameTargetCoordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  apply Subtype.ext
  funext source target
  have cells := selfcore_counted_A_cross_frame_ALL_actual_raw_matrix_cells h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked (rows.backward source) (columns.backward target)
  rw [rows.right_inverse,columns.right_inverse] at cells
  exact propext cells

end
end ReducibleFlow.Formal




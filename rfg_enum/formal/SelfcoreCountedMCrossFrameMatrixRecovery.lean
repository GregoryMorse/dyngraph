module
public import SelfcoreCountedMCrossFrameChildReturnIso
public import SelfcoreMSourceIncidenceLabels

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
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


variable {P D : Type} (h2 child2 r2 : P) (childDifferent2 : child2≠h2) (returnDifferent2 : h2≠r2)
    (returnNotChild2 : r2≠child2) (targets2 : FiniteListing P) (body2 : FiniteListing D) (point2 : D)
    (primitive2 : FlatMarkedWholeIsGraph P h2 child2 r2) (returned2 : SelfcoreTowerReturnGraph D point2)
    (d2 : Nat) (assignment2 : {a : D // returned2.graph.val (some a) none} → Fin (d2+1))
    (previous2 : List (List Nat × Nat))
    (accepted2 : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets2 primitive2.val.val.val child2 r2).1,
        bitValue (levelActualReturnShot primitive2.val.val.val (some r2) child2)],
        (flatMarkedPhysicalMSourceKey targets2 primitive2.val.val.val child2 r2).2.2)::previous2)
      (selectionSize (subtypeListing body2 (fun a => returned2.graph.val (some a) none)).elements
        (fun a => (assignment2 a).val<d2))=true)

    (matrix2 : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets2 primitive2.val.val.val child2 r2).2.2)
      {a : D // returned2.graph.val (some a) none} (fun a => ¬ (assignment2 a).val<d2))

  (iso : GraphIso (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
    (selfcoreIndependentCountedReturnStep h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).graph.val)
  (roots : iso.forward (selfcoreCountedMReturnQuotientEntry h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h)=selfcoreCountedMReturnQuotientEntry h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 h2)

variable (fresh : iso.forward none=none) (mark : C) (mark2 : D)
  (marked : iso.forward ((selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inr mark))=
    (selfcoreCountedMActualFullReturnGraphIso h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).forward (.inr mark2))


include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_actual_entries_exact (q : Q) :
    (selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward (selfcoreNativeOneChildEntry child point q)=
      selfcoreNativeOneChildEntry child2 point2 ((selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward q) := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  have role : labels.forward child=child2 := (selfcore_counted_M_cross_frame_actual_header_child_return_roles h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).2.1
  by_cases same : q=child
  · subst q
    rw [role]
    simpa only [selfcoreNativeOneChildEntry,dite_true] using (selfcore_counted_M_cross_frame_actual_child_entry_coordinate h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked)
  · have neq : labels.forward q≠child2 := fun equal => same (label_iso_injective labels (equal.trans role.symm))
    apply selfcore_native_one_child_ALL_other_cells_are_singletons child2 point2 (labels.forward q) neq
    have coords := selfcore_counted_M_cross_frame_expanded_ALL_quotient_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots (selfcoreNativeOneChildEntry child point q)
    rw [selfcore_native_one_child_ALL_entries_exact] at coords
    exact coords.symm

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFramePhysicalTargetLabels :
    LabelIso (SelfcoreTowerExitTarget primitive.val.val.val (some r) child)
      (SelfcoreTowerExitTarget primitive2.val.val.val (some r2) child2) := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  let graph := selfcoreCountedMCrossFramePrimitiveGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have roles := selfcore_counted_M_cross_frame_actual_header_child_return_roles h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have childRole : graph.forward child=child2 := roles.2.1
  have returnRole : labels.forward r=r2 := roles.2.2
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  change (primitive2.val.val.val child2 (labels.forward a) ∧ some r2≠some (labels.forward a)) ↔
    primitive.val.val.val child a ∧ some r≠some a
  have arcs : primitive2.val.val.val child2 (labels.forward a) ↔ primitive.val.val.val child a := (childRole ▸ graph.edge_iff child a).symm
  constructor
  · rintro ⟨edge,neq⟩
    refine ⟨arcs.mp edge,?_⟩
    intro same
    exact neq (congrArg some (returnRole.symm.trans (congrArg labels.forward (Option.some.inj same))))
  · rintro ⟨edge,neq⟩
    refine ⟨arcs.mpr edge,?_⟩
    intro same
    exact neq (congrArg some (label_iso_injective labels (returnRole.trans (Option.some.inj same))))

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFrameTargetCoordinates :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      (Fin (flatMarkedPhysicalMSourceKey targets2 primitive2.val.val.val child2 r2).2.2) :=
  (selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r).trans
    ((selfcoreCountedMCrossFramePhysicalTargetLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).trans
      (selfcorePrimitiveMOutgoingTargetLabels targets2 primitive2.val.val.val child2 r2).symm)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_actual_target_coordinates
    (target : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2) :
    ((selfcorePrimitiveMOutgoingTargetLabels targets2 primitive2.val.val.val child2 r2).forward
      ((selfcoreCountedMCrossFrameTargetCoordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward target)).val=
      (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward
        ((selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r).forward target).val := by
  simp only [selfcoreCountedMCrossFrameTargetCoordinates,LabelIso.trans,LabelIso.symm]
  rw [LabelIso.right_inverse]
  rfl

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFrameShooterLabels :
    LabelIso {a : C // returned.graph.val (some a) none} {a : D // returned2.graph.val (some a) none} :=
  markedSubtypeLabels (selfcoreCountedMCrossFrameBodyLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked)
    _ _ (fun a => (selfcore_counted_M_cross_frame_ALL_actual_return_shooters_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked a).symm)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_actual_retained_settled_cutoffs
    (source : {a : C // returned.graph.val (some a) none}) :
    (assignment source).val<d ↔
      (assignment2 ((selfcoreCountedMCrossFrameShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward source)).val<d2 := by
  let rows := selfcoreCountedMCrossFrameShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  have first := selfcore_counted_M_original_physical_ALL_child_return_shots h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source
  have second := selfcore_counted_M_original_physical_ALL_child_return_shots h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 (rows.forward source)
  have moved := actual.edge_iff (.inr source.val) (selfcoreNativeOneChildEntry child point r)
  rw [selfcore_counted_M_cross_frame_ALL_child_body_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked source.val,
    (selfcore_counted_M_cross_frame_expanded_header_return_mark_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).2.1] at moved
  exact first.symm.trans (moved.trans second)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_actual_raw_matrix_cells
    (source : {a : C // returned.graph.val (some a) none})
    (target : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2) :
    matrix.val source target ↔ matrix2.val
      ((selfcoreCountedMCrossFrameShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward source)
      ((selfcoreCountedMCrossFrameTargetCoordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward target) := by
  let rows := selfcoreCountedMCrossFrameShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  let columns := selfcoreCountedMCrossFrameTargetCoordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  let oldTargets := selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r
  have first := selfcore_counted_M_original_physical_ALL_raw_incidence_cells h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source target
  have second := selfcore_counted_M_original_physical_ALL_raw_incidence_cells h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 (rows.forward source) (columns.forward target)
  have moved := actual.edge_iff (.inr source.val) (selfcoreNativeOneChildEntry child point (oldTargets.forward target).val)
  rw [selfcore_counted_M_cross_frame_ALL_child_body_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked source.val,
    selfcore_counted_M_cross_frame_ALL_actual_entries_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked] at moved
  have targetsExact := selfcore_counted_M_cross_frame_ALL_actual_target_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked target
  rw [← targetsExact] at moved
  exact first.symm.trans (moved.trans second)

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFrameMatrixLabels :=
  (selfcoreMSourceIncidenceTargetLabels (selfcoreCountedMCrossFrameTargetCoordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked)
    (fun a : {a : C // returned.graph.val (some a) none} => ¬ (assignment a).val<d)).trans
    (selfcoreExitMatrixRowRelabel
      (selfcoreCountedMCrossFrameShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked)
      (fun a => ¬ (assignment a).val<d) (fun a => ¬ (assignment2 a).val<d2)
      (fun a => not_congr (selfcore_counted_M_cross_frame_ALL_actual_retained_settled_cutoffs h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked a).symm))

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ENTIRE_actual_raw_matrix_recovered :
    (selfcoreCountedMCrossFrameMatrixLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward matrix=matrix2 := by
  let rows := selfcoreCountedMCrossFrameShooterLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  let columns := selfcoreCountedMCrossFrameTargetCoordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  apply Subtype.ext
  funext source target
  have cells := selfcore_counted_M_cross_frame_ALL_actual_raw_matrix_cells h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked (rows.backward source) (columns.backward target)
  rw [rows.right_inverse,columns.right_inverse] at cells
  exact propext cells

end
end ReducibleFlow.Formal


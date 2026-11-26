module
public import SelfcoreCountedMCrossFrameMatrixRecovery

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
noncomputable def selfcoreCountedMCrossFramePhysicalCurrentLabels :
    LabelIso {a : Q // a≠child ∧ primitive.val.val.val a r}
      {a : P // a≠child2 ∧ primitive2.val.val.val a r2} := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  let graph := selfcoreCountedMCrossFramePrimitiveGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have roles := selfcore_counted_M_cross_frame_actual_header_child_return_roles h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have childRole : labels.forward child=child2 := roles.2.1
  have returnRole : graph.forward r=r2 := roles.2.2
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  change (labels.forward a≠child2 ∧ primitive2.val.val.val (labels.forward a) r2) ↔ a≠child ∧ primitive.val.val.val a r
  have arcs : primitive2.val.val.val (labels.forward a) r2 ↔ primitive.val.val.val a r := (returnRole ▸ graph.edge_iff a r).symm
  constructor
  · rintro ⟨neq,edge⟩
    exact ⟨fun same => neq ((congrArg labels.forward same).trans childRole),arcs.mp edge⟩
  · rintro ⟨neq,edge⟩
    exact ⟨fun same => neq (label_iso_injective labels (same.trans childRole.symm)),arcs.mpr edge⟩

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFrameCurrentCoordinates :
    LabelIso (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1)
      (Fin (flatMarkedPhysicalMSourceKey targets2 primitive2.val.val.val child2 r2).1) :=
  (selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).trans
    ((selfcoreCountedMCrossFramePhysicalCurrentLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).trans
      (selfcorePrimitiveMCurrentShooterLabels targets2 primitive2.val.val.val child2 r2).symm)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_actual_current_coordinates
    (source : Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1) :
    ((selfcorePrimitiveMCurrentShooterLabels targets2 primitive2.val.val.val child2 r2).forward
      ((selfcoreCountedMCrossFrameCurrentCoordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward source)).val=
    (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward
      ((selfcorePrimitiveMCurrentShooterLabels targets primitive.val.val.val child r).forward source).val := by
  simp only [selfcoreCountedMCrossFrameCurrentCoordinates,LabelIso.trans,LabelIso.symm]
  rw [LabelIso.right_inverse]
  rfl

end
end ReducibleFlow.Formal


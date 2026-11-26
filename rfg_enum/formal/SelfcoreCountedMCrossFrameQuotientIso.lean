module
public import SelfcoreCountedACrossFrameQuotientIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreCountedMReturnQuotientLabel {Q C : Type} (child r : Q) (point : C) :
    Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r} → Q
  | none => r
  | some a => selfcoreNativeOneChildLabel child a.val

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


noncomputable def selfcoreCountedMReturnQuotientEntry (q : Q) :=
  (selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (selfcoreNativeOneChildEntry child point q)

theorem selfcore_counted_M_return_quotient_ALL_actual_entries_exact (q : Q) :
    selfcoreCountedMReturnQuotientLabel child r point (selfcoreCountedMReturnQuotientEntry h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix q)=q := by
  let full := selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have coords : ∀ a,selfcoreCountedMReturnQuotientLabel child r point a=
      selfcoreNativeOneChildLabel child (full.backward a) := by
    intro a
    cases a with
    | none => exact (selfcore_native_one_child_ALL_entries_exact child point r).symm
    | some a => rfl
  rw [coords]
  change selfcoreNativeOneChildLabel child (full.backward (full.forward (selfcoreNativeOneChildEntry child point q)))=q
  rw [full.left_inverse,selfcore_native_one_child_ALL_entries_exact]

theorem selfcore_counted_M_return_quotient_ALL_full_physical_coordinates
    (a : SelfcoreNativeOneChildCarrier Q child C) :
    selfcoreCountedMReturnQuotientLabel child r point
      ((selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward a)=selfcoreNativeOneChildLabel child a := by
  let full := selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have coords : ∀ b,selfcoreCountedMReturnQuotientLabel child r point b=selfcoreNativeOneChildLabel child (full.backward b) := by
    intro b
    cases b with
    | none => exact (selfcore_native_one_child_ALL_entries_exact child point r).symm
    | some b => rfl
  rw [coords,full.left_inverse]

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

include roots in
theorem selfcore_counted_M_cross_frame_ALL_label_fibers_exact (a b) :
    selfcoreCountedMReturnQuotientLabel child r point a=selfcoreCountedMReturnQuotientLabel child r point b ↔
    selfcoreCountedMReturnQuotientLabel child2 r2 point2 (iso.forward a)=selfcoreCountedMReturnQuotientLabel child2 r2 point2 (iso.forward b) := by
  have first := selfcore_counted_M_actual_return_ALL_canonical_component_labels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a b
  have second := selfcore_counted_M_actual_return_ALL_canonical_component_labels h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 (iso.forward a) (iso.forward b)
  have moved := iso_scc_iff (iso.deleted (selfcoreCountedMReturnQuotientEntry h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h)) (a := a) (b := b)
  change SameSCC (deleteVertex _ _) a b ↔ SameSCC (deleteVertex _ (iso.forward _)) (iso.forward a) (iso.forward b) at moved
  rw [roots] at moved
  exact first.symm.trans (component_eq_iff.trans (moved.trans (component_eq_iff.symm.trans second)))

include roots in
noncomputable def selfcoreCountedMCrossFrameQuotientLabels : LabelIso Q P :=
  selfcoreRecoveredQuotientLabels iso (selfcoreCountedMReturnQuotientLabel child r point) (selfcoreCountedMReturnQuotientLabel child2 r2 point2)
    (selfcoreCountedMReturnQuotientEntry h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix) (selfcoreCountedMReturnQuotientEntry h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2)
    (selfcore_counted_M_return_quotient_ALL_actual_entries_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix) (selfcore_counted_M_return_quotient_ALL_actual_entries_exact h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2)
    (selfcore_counted_M_cross_frame_ALL_label_fibers_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots)

include roots in
theorem selfcore_counted_M_cross_frame_ALL_physical_quotient_coordinates (a) :
    (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward (selfcoreCountedMReturnQuotientLabel child r point a)=
    selfcoreCountedMReturnQuotientLabel child2 r2 point2 (iso.forward a) :=
  selfcore_recovered_quotient_ALL_physical_labels iso _ _ _ _ _ _ _ a

include roots in
noncomputable def selfcoreCountedMCrossFramePrimitiveGraphIso : GraphIso primitive.val.val.val primitive2.val.val.val := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have coords := selfcore_counted_M_cross_frame_ALL_physical_quotient_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have first := selfcore_counted_M_actual_return_quotient_ENTIRE_source_primitive h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have second := selfcore_counted_M_actual_return_quotient_ENTIRE_source_primitive h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2
  refine ⟨labels.forward,labels.backward,labels.left_inverse,labels.right_inverse,?_⟩
  intro q p
  rw [← first,← second]
  constructor
  · rintro ⟨neq,a,b,source,target,edge⟩
    refine ⟨fun same => neq (label_iso_injective labels same),iso.forward a,iso.forward b,?_,?_,(iso.edge_iff a b).mp edge⟩
    · exact (coords a).symm.trans (congrArg labels.forward source)
    · exact (coords b).symm.trans (congrArg labels.forward target)
  · rintro ⟨neq,a,b,source,target,edge⟩
    refine ⟨fun same => neq (congrArg labels.forward same),iso.backward a,iso.backward b,?_,?_,?_⟩
    · apply label_iso_injective labels
      exact (coords (iso.backward a)).trans ((congrArg (selfcoreCountedMReturnQuotientLabel child2 r2 point2) (iso.right_inverse a)).trans source)
    · apply label_iso_injective labels
      exact (coords (iso.backward b)).trans ((congrArg (selfcoreCountedMReturnQuotientLabel child2 r2 point2) (iso.right_inverse b)).trans target)
    · exact (iso.edge_iff (iso.backward a) (iso.backward b)).mpr (by simpa only [iso.right_inverse] using edge)

variable (fresh : iso.forward none=none) (mark : C) (mark2 : D)
  (marked : iso.forward ((selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inr mark))=
    (selfcoreCountedMActualFullReturnGraphIso h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).forward (.inr mark2))

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_actual_header_child_return_roles :
    (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward h=h2 ∧
    (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward child=child2 ∧
    (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward r=r2 := by
  have coords := selfcore_counted_M_cross_frame_ALL_physical_quotient_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  refine ⟨?_,?_,?_⟩
  · change selfcoreCountedMReturnQuotientLabel child2 r2 point2
      (iso.forward (selfcoreCountedMReturnQuotientEntry h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h))=h2
    rw [roots]
    exact selfcore_counted_M_return_quotient_ALL_actual_entries_exact h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 h2
  · have atMark := coords ((selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward (.inr mark))
    rw [marked,selfcore_counted_M_return_quotient_ALL_full_physical_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix,
      selfcore_counted_M_return_quotient_ALL_full_physical_coordinates h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2] at atMark
    exact atMark
  · have atReturn := coords none
    rw [fresh] at atReturn
    exact atReturn

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_WHOLE_primitive_arity_and_FULL_source_key :
    targets.elements.length=targets2.elements.length ∧
    flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r=
      flatMarkedPhysicalMSourceKey targets2 primitive2.val.val.val child2 r2 := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  let graph := selfcoreCountedMCrossFramePrimitiveGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have roles := selfcore_counted_M_cross_frame_actual_header_child_return_roles h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have childRole : graph.forward child=child2 := roles.2.1
  have returnRole : graph.forward r=r2 := roles.2.2
  have indegree := selection_size_marked_relabel targets targets2 labels
    (fun a => primitive.val.val.val a r) (fun a => primitive2.val.val.val a r2) (by
      intro a
      have edges := graph.edge_iff a r
      rw [returnRole] at edges
      exact edges.symm)
  have outdegree := selection_size_marked_relabel targets targets2 labels
    (fun a => primitive.val.val.val child a) (fun a => primitive2.val.val.val child2 a) (by
      intro a
      have edges := graph.edge_iff child a
      rw [childRole] at edges
      exact edges.symm)
  have shot : primitive2.val.val.val child2 r2=primitive.val.val.val child r := by
    have edges := graph.edge_iff child r
    rw [childRole,returnRole] at edges
    exact propext edges.symm
  constructor
  · exact bijection_listing_length targets targets2 labels.forward labels.backward labels.left_inverse labels.right_inverse
  · change (selectionSize targets.elements (fun a => primitive.val.val.val a r)-bitValue (decide (primitive.val.val.val child r)),
        bitValue (decide (primitive.val.val.val child r)),selectionSize targets.elements (fun a => primitive.val.val.val child a)-bitValue (decide (primitive.val.val.val child r)))=
      (selectionSize targets2.elements (fun a => primitive2.val.val.val a r2)-bitValue (decide (primitive2.val.val.val child2 r2)),
        bitValue (decide (primitive2.val.val.val child2 r2)),selectionSize targets2.elements (fun a => primitive2.val.val.val child2 a)-bitValue (decide (primitive2.val.val.val child2 r2)))
    rw [indegree,outdegree,shot]

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_WHOLE_child_support_exact (a) :
    selfcoreCountedMReturnQuotientLabel child r point a=child ↔
      selfcoreCountedMReturnQuotientLabel child2 r2 point2 (iso.forward a)=child2 := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have role : labels.forward child=child2 :=
    (selfcore_counted_M_cross_frame_actual_header_child_return_roles h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).2.1
  have coords := selfcore_counted_M_cross_frame_ALL_physical_quotient_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots a
  constructor
  · intro same
    exact coords.symm.trans ((congrArg labels.forward same).trans role)
  · intro same
    apply label_iso_injective labels
    exact coords.trans (same.trans role.symm)

noncomputable def selfcoreCountedMCrossFrameExpandedGraphIso :
    GraphIso (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (selfcoreCountedMOriginalPhysicalGraph h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).val.val :=
  (selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).trans
    (iso.trans (selfcoreCountedMActualFullReturnGraphIso h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).symm)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_expanded_header_return_mark_coordinates :
    (selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward (selfcoreNativeOneChildEntry child point h)=selfcoreNativeOneChildEntry child2 point2 h2 ∧
    (selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward (selfcoreNativeOneChildEntry child point r)=selfcoreNativeOneChildEntry child2 point2 r2 ∧
    (selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward (.inr mark)=.inr mark2 := by
  let first := selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let second := selfcoreCountedMActualFullReturnGraphIso h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2
  have return1 : first.forward (selfcoreNativeOneChildEntry child point r)=none := level_return_encode_return _
  have return2 : second.forward (selfcoreNativeOneChildEntry child2 point2 r2)=none := level_return_encode_return _
  refine ⟨?_,?_,?_⟩
  · change second.backward (iso.forward (first.forward (selfcoreNativeOneChildEntry child point h)))=_
    change iso.forward (first.forward (selfcoreNativeOneChildEntry child point h))=second.forward (selfcoreNativeOneChildEntry child2 point2 h2) at roots
    rw [roots,second.left_inverse]
  · change second.backward (iso.forward (first.forward (selfcoreNativeOneChildEntry child point r)))=_
    rw [return1,fresh,← return2,second.left_inverse]
  · change second.backward (iso.forward (first.forward (.inr mark)))=_
    rw [marked,second.left_inverse]

end
end ReducibleFlow.Formal


module
public import SelfcoreCountedMCrossFrameQuotientIso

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


theorem selfcore_counted_M_actual_return_shooter_iff_exterior_edge (a : C) :
    returned.graph.val (some a) none ↔
      ∃ b,selfcoreNativeOneChildLabel child b≠child ∧ (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val (.inr a) b := by
  constructor
  · intro shooter
    let source : {a : C // returned.graph.val (some a) none} := ⟨a,shooter⟩
    by_cases retained : (assignment source).val<d
    · refine ⟨selfcoreNativeOneChildEntry child point r,?_,?_⟩
      · rw [selfcore_native_one_child_ALL_entries_exact]; exact returnNotChild
      · exact (selfcore_counted_M_original_physical_ALL_child_return_shots h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source).mpr retained
    · obtain ⟨target,edge⟩ := matrix.property.2 source retained
      let physical := (selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r).forward target
      have arc : primitive.val.val.val child physical.val := physical.property.1
      have neq : physical.val≠child := by
        intro same
        exact primitive.val.val.property.2.2 child (by simpa only [same] using arc)
      refine ⟨selfcoreNativeOneChildEntry child point physical.val,?_,?_⟩
      · rw [selfcore_native_one_child_ALL_entries_exact]; exact neq
      · exact (selfcore_counted_M_original_physical_ALL_raw_incidence_cells h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source target).mpr edge
  · rintro ⟨b,outside,edge⟩
    let graph := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
    have recovered := graph.property.1 child
    have childSame : (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted).returns child=
        selfcoreNativeOneChildReturnGraph child point body returned := by
      simp [selfcoreIndependentCountedMOriginalFrame,selfcorePhysicalBranchNativeFrame,selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns]
    rw [childSame] at recovered
    have cells := congrFun (congrFun recovered (some ((selfcoreNativeOneChildCellLabels (C := C) child).forward a))) none
    apply (selfcore_native_one_child_WHOLE_return_graph_body_and_shooters_exact child point body returned).2 a |>.mp
    apply Eq.mp cells
    exact ⟨b,outside,edge⟩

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


include roots in
theorem selfcore_counted_M_cross_frame_expanded_ALL_quotient_coordinates (a) :
    (selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots).forward (selfcoreNativeOneChildLabel child a)=
      selfcoreNativeOneChildLabel child2 ((selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward a) := by
  let first := selfcoreCountedMActualFullReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let second := selfcoreCountedMActualFullReturnGraphIso h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  have coords := selfcore_counted_M_cross_frame_ALL_physical_quotient_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots (first.forward a)
  rw [selfcore_counted_M_return_quotient_ALL_full_physical_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix] at coords
  have decoded := selfcore_counted_M_return_quotient_ALL_full_physical_coordinates h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 (actual.forward a)
  change selfcoreCountedMReturnQuotientLabel child2 r2 point2 (second.forward (second.backward (iso.forward (first.forward a))))=_ at decoded
  rw [second.right_inverse] at decoded
  exact coords.trans decoded

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_expanded_WHOLE_child_support_exact (a) :
    selfcoreNativeOneChildLabel child a=child ↔
      selfcoreNativeOneChildLabel child2 ((selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward a)=child2 := by
  let labels := selfcoreCountedMCrossFrameQuotientLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots
  have role : labels.forward child=child2 :=
    (selfcore_counted_M_cross_frame_actual_header_child_return_roles h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).2.1
  have coords := selfcore_counted_M_cross_frame_expanded_ALL_quotient_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots a
  exact ⟨fun same => coords.symm.trans ((congrArg labels.forward same).trans role),
    fun same => label_iso_injective labels (coords.trans (same.trans role.symm))⟩

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFrameBodyLabels : LabelIso C D := by
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  let whole : LabelIso (SelfcoreNativeOneChildCarrier Q child C) (SelfcoreNativeOneChildCarrier P child2 D) :=
    ⟨actual.forward,actual.backward,actual.left_inverse,actual.right_inverse⟩
  let cells := markedSubtypeLabels whole (fun a => selfcoreNativeOneChildLabel child a=child)
    (fun a => selfcoreNativeOneChildLabel child2 a=child2)
    (fun a => (selfcore_counted_M_cross_frame_expanded_WHOLE_child_support_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked a).symm)
  exact (selfcoreNativeOneChildCellLabels child).trans (cells.trans (selfcoreNativeOneChildCellLabels child2).symm)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_child_body_coordinates (a : C) :
    (selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward (.inr a)=.inr
      ((selfcoreCountedMCrossFrameBodyLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward a) := by
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  let cell := selfcoreNativeOneChildCellLabels (C := D) child2
  let image : SelfcoreTowerCell (selfcoreNativeOneChildLabel child2) child2 :=
    ⟨actual.forward (.inr a),(selfcore_counted_M_cross_frame_expanded_WHOLE_child_support_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked (.inr a)).mp rfl⟩
  exact (congrArg Subtype.val (cell.right_inverse image)).symm

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_actual_child_entry_coordinate :
    (selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso).forward (.inr point)=.inr point2 := by
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  let oldG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newG := selfcoreCountedMOriginalPhysicalGraph h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2
  have support := selfcore_counted_M_cross_frame_expanded_WHOLE_child_support_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have strong := graph_iso_strong (selfcoreCountedMActualFullReturnGraphIso h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).symm
    (selfcoreIndependentCountedReturnStep h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2).graph.property.1
  apply common_entry_unique (E := newG.val.val) (S := fun a => selfcoreNativeOneChildLabel child2 a=child2)
    (root := selfcoreNativeOneChildEntry child2 point2 h2)
  · rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm childDifferent2
  · exact (support (.inr point)).mp rfl
  · exact strong _ _
  · intro u v outside member edge
    have oldMember : selfcoreNativeOneChildLabel child (actual.backward v)=child :=
      (support (actual.backward v)).mpr (by
        change selfcoreNativeOneChildLabel child2 (actual.forward (actual.backward v))=child2
        rw [actual.right_inverse]; exact member)
    have oldOutside : selfcoreNativeOneChildLabel child (actual.backward u)≠child := by
      intro atChild
      have seen := (support (actual.backward u)).mp atChild
      change selfcoreNativeOneChildLabel child2 (actual.forward (actual.backward u))=child2 at seen
      rw [actual.right_inverse] at seen
      exact outside seen
    have oldEdge : oldG.val.val (actual.backward u) (actual.backward v) :=
      (actual.edge_iff (actual.backward u) (actual.backward v)).mpr (by simpa only [actual.right_inverse] using edge)
    have entered := oldG.val.property.2.2.2.1 _ _ oldEdge (fun same => oldOutside (same.trans oldMember))
    rw [oldMember] at entered
    have original : actual.backward v=(.inr point : SelfcoreNativeOneChildCarrier Q child C) := by
      simpa only [selfcoreNativeOneChildEntry,dite_true] using entered
    exact (actual.right_inverse v).symm.trans (congrArg actual.forward original)
  · intro u v outside member edge
    have entered := newG.val.property.2.2.2.1 u v edge (fun same => outside (same.trans member))
    rw [member] at entered
    simpa only [selfcoreNativeOneChildEntry,dite_true] using entered

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_child_body_entry_and_mark_exact :
    (selfcoreCountedMCrossFrameBodyLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward point=point2 ∧
    (selfcoreCountedMCrossFrameBodyLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward mark=mark2 := by
  have coords := selfcore_counted_M_cross_frame_ALL_child_body_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have markedActual := (selfcore_counted_M_cross_frame_expanded_header_return_mark_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).2.2
  exact ⟨Sum.inr.inj ((coords point).symm.trans (selfcore_counted_M_cross_frame_actual_child_entry_coordinate h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked)),
    Sum.inr.inj ((coords mark).symm.trans markedActual)⟩

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_ALL_actual_return_shooters_exact (a : C) :
    returned.graph.val (some a) none ↔ returned2.graph.val
      (some ((selfcoreCountedMCrossFrameBodyLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward a)) none := by
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  have coords := selfcore_counted_M_cross_frame_ALL_child_body_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have support := selfcore_counted_M_cross_frame_expanded_WHOLE_child_support_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  rw [selfcore_counted_M_actual_return_shooter_iff_exterior_edge h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix,selfcore_counted_M_actual_return_shooter_iff_exterior_edge h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2]
  constructor
  · rintro ⟨b,outside,edge⟩
    refine ⟨actual.forward b,fun member => outside ((support b).mpr member),?_⟩
    have moved := (actual.edge_iff (.inr a) b).mp edge
    rw [coords a] at moved
    exact moved
  · rintro ⟨b,outside,edge⟩
    refine ⟨actual.backward b,?_,?_⟩
    · intro member
      have moved := (support (actual.backward b)).mp member
      change selfcoreNativeOneChildLabel child2 (actual.forward (actual.backward b))=child2 at moved
      rw [actual.right_inverse] at moved
      exact outside moved
    · apply (actual.edge_iff (.inr a) (actual.backward b)).mpr
      rw [coords a,actual.right_inverse]
      exact edge

include roots fresh marked in
noncomputable def selfcoreCountedMCrossFrameChildReturnGraphIso : GraphIso returned.graph.val returned2.graph.val := by
  let labels := selfcoreCountedMCrossFrameBodyLabels h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  let actual := selfcoreCountedMCrossFrameExpandedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso
  have coords := selfcore_counted_M_cross_frame_ALL_child_body_coordinates h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  have entry : labels.forward point=point2 := (selfcore_counted_M_cross_frame_child_body_entry_and_mark_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).1
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact ⟨fun edge => False.elim (returned.graph.property.2.1 none edge),fun edge => False.elim (returned2.graph.property.2.1 none edge)⟩
      | some b =>
        change returned.graph.val none (some b) ↔ returned2.graph.val none (some (labels.forward b))
        rw [returned.returnRow,returned2.returnRow]
        exact ⟨fun same => (congrArg labels.forward same).trans entry,fun same => label_iso_injective labels (same.trans entry.symm)⟩
    | some a =>
      cases b with
      | none => exact selfcore_counted_M_cross_frame_ALL_actual_return_shooters_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked a
      | some b =>
        have first := selfcore_counted_M_original_physical_ALL_internal_child_edges h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a b
        have second := selfcore_counted_M_original_physical_ALL_internal_child_edges h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 (labels.forward a) (labels.forward b)
        have moved := actual.edge_iff (.inr a) (.inr b)
        rw [coords a,coords b] at moved
        exact first.symm.trans (moved.trans second)

include roots fresh marked in
theorem selfcore_counted_M_cross_frame_FULL_child_return_fresh_entry_mark_coordinates :
    (selfcoreCountedMCrossFrameChildReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward none=none ∧
    (selfcoreCountedMCrossFrameChildReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward (some point)=some point2 ∧
    (selfcoreCountedMCrossFrameChildReturnGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked).forward (some mark)=some mark2 := by
  have coords := selfcore_counted_M_cross_frame_child_body_entry_and_mark_exact h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix h2 child2 r2 childDifferent2 returnDifferent2 returnNotChild2 targets2 body2 point2 primitive2 returned2 d2 assignment2 previous2 accepted2 matrix2 iso roots fresh mark mark2 marked
  exact ⟨rfl,congrArg some coords.1,congrArg some coords.2⟩

end
end ReducibleFlow.Formal


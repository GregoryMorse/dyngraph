module
public import SelfcoreCountedACrossFrameQuotientIso
public import SelfcoreCountedARawPhysicalCells

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
theorem selfcore_counted_A_actual_return_shooter_iff_exterior_edge
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun a => primitive.val.val child a)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) (a : C) :
    returned.graph.val (some a) none ↔
      ∃ b,selfcoreNativeOneChildLabel child b≠child ∧
        (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val (.inr a) b := by
  constructor
  · intro shooter
    let source : {a : C // returned.graph.val (some a) none} := ⟨a,shooter⟩
    obtain ⟨target,edge⟩ := matrix.property.2 source trivial
    let physical := (selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child).forward target
    have arc : primitive.val.val child physical.val := physical.property.1
    have neq : physical.val≠child := by
      intro same
      exact primitive.val.property.2.2 child (by simpa only [same] using arc)
    refine ⟨selfcoreNativeOneChildEntry child point physical.val,?_,?_⟩
    · rw [selfcore_native_one_child_ALL_entries_exact]; exact neq
    · exact (selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets body point primitive returned different matrix source target).mpr edge
  · rintro ⟨b,outside,edge⟩
    exact selfcore_counted_A_original_physical_ALL_exterior_sources_are_return_shooters h child targets body point primitive returned different matrix a b outside edge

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
noncomputable def selfcoreCountedACrossFrameBodyLabels : LabelIso C D := by
  let whole : LabelIso (SelfcoreNativeOneChildCarrier Q child C) (SelfcoreNativeOneChildCarrier P child2 D) :=
    ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  let cells := markedSubtypeLabels whole (fun a => selfcoreNativeOneChildLabel child a=child)
    (fun a => selfcoreNativeOneChildLabel child2 a=child2)
    (fun a => (selfcore_counted_A_cross_frame_WHOLE_child_support_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked a).symm)
  exact (selfcoreNativeOneChildCellLabels child).trans (cells.trans (selfcoreNativeOneChildCellLabels child2).symm)

include roots marked in
theorem selfcore_counted_A_cross_frame_ALL_child_body_coordinates (a : C) :
    iso.forward (.inr a)=.inr
      ((selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward a) := by
  let cell := (selfcoreNativeOneChildCellLabels (C := D) child2)
  let image : SelfcoreTowerCell (selfcoreNativeOneChildLabel child2) child2 :=
    ⟨iso.forward (.inr a),(selfcore_counted_A_cross_frame_WHOLE_child_support_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked (.inr a)).mp rfl⟩
  exact (congrArg Subtype.val (cell.right_inverse image)).symm

include roots marked in
theorem selfcore_counted_A_cross_frame_actual_child_entry_coordinate :
    iso.forward (.inr point)=.inr point2 := by
  let oldG := selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix
  let newG := selfcoreCountedAOriginalPhysicalGraph h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2
  have support := selfcore_counted_A_cross_frame_WHOLE_child_support_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  apply common_entry_unique (E := newG.val.val) (S := fun a => selfcoreNativeOneChildLabel child2 a=child2)
    (root := selfcoreNativeOneChildEntry child2 point2 h2)
  · rw [selfcore_native_one_child_ALL_entries_exact]
    exact Ne.symm different2
  · exact (support (.inr point)).mp rfl
  · exact (selfcoreIndependentCountedAGraph h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2).property.1 _ _
  · intro u v outside member edge
    have oldMember : selfcoreNativeOneChildLabel child (iso.backward v)=child :=
      (support (iso.backward v)).mpr (by simpa only [iso.right_inverse] using member)
    have oldOutside : selfcoreNativeOneChildLabel child (iso.backward u)≠child := by
      intro atChild
      have seen := (support (iso.backward u)).mp atChild
      exact outside (by simpa only [iso.right_inverse] using seen)
    have newEdge : (selfcoreIndependentCountedAGraph h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2).val u v := edge
    have oldEdge : oldG.val.val (iso.backward u) (iso.backward v) :=
      (iso.edge_iff (iso.backward u) (iso.backward v)).mpr (by simpa only [iso.right_inverse] using newEdge)
    have entered := oldG.val.property.2.2.2.1 _ _ oldEdge (fun same => oldOutside (same.trans oldMember))
    rw [oldMember] at entered
    have original : iso.backward v=(.inr point : SelfcoreNativeOneChildCarrier Q child C) := by
      simpa only [selfcoreNativeOneChildEntry,dite_true] using entered
    exact (iso.right_inverse v).symm.trans (congrArg iso.forward original)
  · intro u v outside member edge
    have entered := newG.val.property.2.2.2.1 u v edge (fun same => outside (same.trans member))
    rw [member] at entered
    simpa only [selfcoreNativeOneChildEntry,dite_true] using entered

include roots marked in
theorem selfcore_counted_A_cross_frame_child_body_entry_and_mark_exact :
    (selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward point=point2 ∧
    (selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward mark=mark2 := by
  have coords := selfcore_counted_A_cross_frame_ALL_child_body_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  constructor
  · exact Sum.inr.inj ((coords point).symm.trans
      (selfcore_counted_A_cross_frame_actual_child_entry_coordinate h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked))
  · exact Sum.inr.inj ((coords mark).symm.trans marked)

include roots marked in
theorem selfcore_counted_A_cross_frame_ALL_actual_return_shooters_exact (a : C) :
    returned.graph.val (some a) none ↔ returned2.graph.val
      (some ((selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward a)) none := by
  let labels := selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  have coords := selfcore_counted_A_cross_frame_ALL_child_body_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  have support := selfcore_counted_A_cross_frame_WHOLE_child_support_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  rw [selfcore_counted_A_actual_return_shooter_iff_exterior_edge h child targets body point primitive returned different matrix,
    selfcore_counted_A_actual_return_shooter_iff_exterior_edge h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2]
  constructor
  · rintro ⟨b,outside,edge⟩
    refine ⟨iso.forward b,fun member => outside ((support b).mpr member),?_⟩
    have moved := (iso.edge_iff (.inr a) b).mp edge
    rw [coords a] at moved
    exact moved
  · rintro ⟨b,outside,edge⟩
    refine ⟨iso.backward b,?_,?_⟩
    · intro member
      have moved := (support (iso.backward b)).mp member
      exact outside (by simpa only [iso.right_inverse] using moved)
    · apply (iso.edge_iff (.inr a) (iso.backward b)).mpr
      rw [coords a,iso.right_inverse]
      exact edge

include roots marked in
noncomputable def selfcoreCountedACrossFrameChildReturnGraphIso : GraphIso returned.graph.val returned2.graph.val := by
  let labels := selfcoreCountedACrossFrameBodyLabels h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  have coords := selfcore_counted_A_cross_frame_ALL_child_body_coordinates h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  have entry : labels.forward point=point2 :=
    (selfcore_counted_A_cross_frame_child_body_entry_and_mark_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).1
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact ⟨fun edge => False.elim (returned.graph.property.2.1 none edge),
          fun edge => False.elim (returned2.graph.property.2.1 none edge)⟩
      | some b =>
        change returned.graph.val none (some b) ↔ returned2.graph.val none (some (labels.forward b))
        rw [returned.returnRow,returned2.returnRow]
        exact ⟨fun same => (congrArg labels.forward same).trans entry,
          fun same => label_iso_injective labels (same.trans entry.symm)⟩
    | some a =>
      cases b with
      | none => exact selfcore_counted_A_cross_frame_ALL_actual_return_shooters_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked a
      | some b =>
        have first := selfcore_counted_A_original_physical_ALL_internal_child_edges h child targets body point primitive returned different matrix a b
        have second := selfcore_counted_A_original_physical_ALL_internal_child_edges h2 child2 targets2 body2 point2 primitive2 returned2 different2 matrix2 (labels.forward a) (labels.forward b)
        have moved := iso.edge_iff (.inr a) (.inr b)
        rw [coords a,coords b] at moved
        exact first.symm.trans (moved.trans second)

include roots marked in
theorem selfcore_counted_A_cross_frame_FULL_child_return_fresh_entry_mark_coordinates :
    (selfcoreCountedACrossFrameChildReturnGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward none=none ∧
    (selfcoreCountedACrossFrameChildReturnGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward (some point)=some point2 ∧
    (selfcoreCountedACrossFrameChildReturnGraphIso h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked).forward (some mark)=some mark2 := by
  have coords := selfcore_counted_A_cross_frame_child_body_entry_and_mark_exact h child h2 child2 targets targets2 body body2 point point2 primitive primitive2 returned returned2 different different2 matrix matrix2 iso roots mark mark2 marked
  exact ⟨rfl,congrArg some coords.1,congrArg some coords.2⟩

end
end ReducibleFlow.Formal


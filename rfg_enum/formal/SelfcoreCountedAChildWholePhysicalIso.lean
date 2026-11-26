module
public import SelfcoreCountedARawPhysicalCells

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreCountedAChildWholePhysicalIso_quotientEdge {V Q : Type} {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (graph : SingleEntryInflationGraph outer label entry)
    (a b : V) (different : label a≠label b) (edge : graph.val a b) : outer (label a) (label b) := by
  rw [← graph.property.2.2.2.2]
  exact ⟨different,a,b,rfl,rfl,edge⟩

section
variable {Q C D : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (childDifferent : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True))
    (newBody : FiniteListing D) (newPoint : D) (newReturn : SelfcoreTowerReturnGraph D newPoint)
    (iso : GraphIso returned.graph.val newReturn.graph.val) (fresh : iso.forward none=none)
    (root : iso.forward (some point)=some newPoint)

noncomputable def selfcoreCountedAChildRelabeledMatrix :=
  (selfcoreCountedAChildMatrixLabels (selfcoreReturnIsoShooterLabels iso fresh)).forward matrix

noncomputable def selfcoreCountedAChildRelabeledPhysicalGraph :=
  selfcoreCountedAOriginalPhysicalGraph h child targets newBody newPoint primitive newReturn childDifferent
    (selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn iso fresh)

include root in
noncomputable def selfcoreCountedAChildWholePhysicalGraphIso :
    GraphIso (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned childDifferent matrix).val.val
      (selfcoreCountedAChildRelabeledPhysicalGraph h child targets point primitive returned childDifferent matrix newBody newPoint newReturn iso fresh).val.val := by
  let nm := selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn iso fresh
  let oldG := selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned childDifferent matrix
  let newG := selfcoreCountedAOriginalPhysicalGraph h child targets newBody newPoint primitive newReturn childDifferent nm
  let physical := selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh
  let labels := selfcoreReturnIsoWholeBodyLabels iso fresh
  let shooters := selfcoreReturnIsoShooterLabels iso fresh
  have entryCoords : ∀ q,physical.forward (selfcoreNativeOneChildEntry child point q)=selfcoreNativeOneChildEntry child newPoint q :=
    selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root
  have labelCoords : ∀ b,selfcoreNativeOneChildLabel child (physical.forward b)=selfcoreNativeOneChildLabel child b :=
    selfcore_counted_M_child_expanded_ALL_labels child point returned newPoint newReturn iso fresh
  have singletonEdges : ∀ q,q≠child → ∀ b,oldG.val.val (selfcoreNativeOneChildEntry child point q) b ↔
      newG.val.val (physical.forward (selfcoreNativeOneChildEntry child point q)) (physical.forward b) := by
    intro q different b
    have first := selfcore_counted_A_original_physical_ALL_singleton_source_edges h child targets body point primitive returned childDifferent matrix q different b
    have second := selfcore_counted_A_original_physical_ALL_singleton_source_edges h child targets newBody newPoint primitive newReturn childDifferent nm q different (physical.forward b)
    rw [labelCoords,← entryCoords,← entryCoords] at second
    have pointEq : b=selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b) ↔
        physical.forward b=physical.forward (selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b)) :=
      ⟨congrArg physical.forward,label_iso_injective physical⟩
    exact first.trans ((and_congr pointEq Iff.rfl).trans second.symm)
  have childExternal : ∀ a q,q≠child → (oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point q) ↔
      newG.val.val (.inr (labels.forward a)) (selfcoreNativeOneChildEntry child newPoint q)) := by
    intro a q different
    have shooterIff : returned.graph.val (some a) none ↔ newReturn.graph.val (some (labels.forward a)) none := by
      have edge := iso.edge_iff (some a) none
      rw [fresh,selfcore_return_iso_WHOLE_body_ALL_forward_coordinates iso fresh a] at edge
      exact edge
    by_cases shooter : returned.graph.val (some a) none
    · let source : {a : C // returned.graph.val (some a) none} := ⟨a,shooter⟩
      let newSource := shooters.forward source
      have sourceEq : newSource.val=labels.forward a := selfcore_return_iso_WHOLE_body_ALL_shooter_coordinates iso fresh source
      by_cases arc : primitive.val.val child q
      · let physicalTarget : SelfcoreTowerExitTarget primitive.val.val none child :=
          ⟨q,arc,by simp⟩
        let targetLabels := selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child
        let target := targetLabels.backward physicalTarget
        have targetEq : (targetLabels.forward target).val=q := congrArg Subtype.val (targetLabels.right_inverse physicalTarget)
        have first := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets body point primitive returned childDifferent matrix source target
        have second := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets newBody newPoint primitive newReturn childDifferent nm newSource target
        change oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point (targetLabels.forward target).val) ↔ matrix.val source target at first
        change newG.val.val (.inr newSource.val) (selfcoreNativeOneChildEntry child newPoint (targetLabels.forward target).val) ↔ nm.val newSource target at second
        rw [targetEq] at first
        rw [sourceEq,targetEq] at second
        have cells := selfcore_counted_A_child_matrix_ALL_literal_row_target_cells shooters matrix source target
        exact first.trans (cells.symm.trans second.symm)
  
      · constructor
        · intro edge
          have witnessed := portPrivate_SelfcoreCountedAChildWholePhysicalIso_quotientEdge oldG.val (.inr a) (selfcoreNativeOneChildEntry child point q)
            (by change child≠selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm different) edge
          change primitive.val.val child (selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q)) at witnessed
          rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
          exact False.elim (arc witnessed)
        · intro edge
          have witnessed := portPrivate_SelfcoreCountedAChildWholePhysicalIso_quotientEdge newG.val (.inr (labels.forward a)) (selfcoreNativeOneChildEntry child newPoint q)
            (by change child≠selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child newPoint q); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm different) edge
          change primitive.val.val child (selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child newPoint q)) at witnessed
          rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
          exact False.elim (arc witnessed)
    · constructor
      · intro edge
        exact False.elim (shooter (selfcore_counted_A_original_physical_ALL_exterior_sources_are_return_shooters h child targets body point primitive returned childDifferent matrix a (selfcoreNativeOneChildEntry child point q)
          (by rw [selfcore_native_one_child_ALL_entries_exact]; exact different) edge))
      · intro edge
        exact False.elim (shooter (shooterIff.mpr (selfcore_counted_A_original_physical_ALL_exterior_sources_are_return_shooters h child targets newBody newPoint primitive newReturn childDifferent nm (labels.forward a) (selfcoreNativeOneChildEntry child newPoint q)
          (by rw [selfcore_native_one_child_ALL_entries_exact]; exact different) edge)))
  refine ⟨physical.forward,physical.backward,physical.left_inverse,physical.right_inverse,?_⟩
  intro a b
  cases a with
  | inl q =>
    have entry : selfcoreNativeOneChildEntry child point q.val=(.inl q : SelfcoreNativeOneChildCarrier Q child C) := by
      simp only [selfcoreNativeOneChildEntry,dite_eq_right q.property]
    exact entry ▸ singletonEdges q.val q.property b
  | inr a =>
    cases b with
    | inr b =>
      exact (selfcore_counted_A_original_physical_ALL_internal_child_edges h child targets body point primitive returned childDifferent matrix a b).trans
        ((selfcore_counted_M_child_transport_ALL_internal_return_edges point returned newPoint newReturn iso fresh a b).trans
          (selfcore_counted_A_original_physical_ALL_internal_child_edges h child targets newBody newPoint primitive newReturn childDifferent nm (labels.forward a) (labels.forward b)).symm)
    | inl q =>
      have entry : selfcoreNativeOneChildEntry child point q.val=(.inl q : SelfcoreNativeOneChildCarrier Q child C) := by
        simp only [selfcoreNativeOneChildEntry,dite_eq_right q.property]
      have matched := childExternal a q.val q.property
      rw [← entryCoords] at matched
      exact entry ▸ matched

include root in
noncomputable def selfcoreCountedAChildWholeNativeGraphIso :
    GraphIso (selfcoreIndependentCountedAGraph h child targets body point primitive returned childDifferent matrix).val
      (selfcoreIndependentCountedAGraph h child targets newBody newPoint primitive newReturn childDifferent
        (selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn iso fresh)).val :=
  selfcoreCountedAChildWholePhysicalGraphIso h child targets body point primitive returned childDifferent matrix
    newBody newPoint newReturn iso fresh root

include root in
theorem selfcore_counted_A_child_WHOLE_native_header_and_child_entry_coordinates :
    (selfcoreCountedAChildWholeNativeGraphIso h child targets body point primitive returned childDifferent matrix
      newBody newPoint newReturn iso fresh root).forward (selfcoreNativeOneChildEntry child point h)=
      selfcoreNativeOneChildEntry child newPoint h ∧
    (selfcoreCountedAChildWholeNativeGraphIso h child targets body point primitive returned childDifferent matrix
      newBody newPoint newReturn iso fresh root).forward (.inr point)=.inr newPoint := by
  constructor
  · exact selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root h
  · have pointEq := selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root child
    change (selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh).forward (.inr point)=.inr newPoint
    simpa only [selfcoreNativeOneChildEntry,dite_true] using pointEq

end
end ReducibleFlow.Formal


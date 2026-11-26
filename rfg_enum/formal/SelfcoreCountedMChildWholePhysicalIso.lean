module
public import SelfcoreCountedMChildBodyTransport

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreCountedMChildWholePhysicalIso_quotientEdge {V Q : Type} {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (graph : SingleEntryInflationGraph outer label entry)
    (a b : V) (different : label a≠label b) (edge : graph.val a b) : outer (label a) (label b) := by
  rw [← graph.property.2.2.2.2]
  exact ⟨different,a,b,rfl,rfl,edge⟩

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

public theorem portPrivate_SelfcoreCountedMChildWholePhysicalIso_exteriorEligible (a : C) (b : SelfcoreNativeOneChildCarrier Q child C)
    (outside : selfcoreNativeOneChildLabel child b≠child)
    (edge : (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val (.inr a) b) :
    returned.graph.val (some a) none := by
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


include root in
noncomputable def selfcoreCountedMChildWholePhysicalGraphIso :
    GraphIso (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (selfcoreCountedMChildRelabeledPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).val.val := by
  let ng := selfcore_counted_M_child_transport_actual_reverse_guard h child r targets body point primitive returned d assignment previous accepted newBody newPoint newReturn iso fresh
  let na := selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh
  let nm := selfcoreCountedMChildRelabeledMatrix h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh
  let oldG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm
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
    have first := selfcore_counted_M_original_physical_ALL_singleton_source_edges h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix q different b
    have second := selfcore_counted_M_original_physical_ALL_singleton_source_edges h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm q different (physical.forward b)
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
      by_cases atReturn : q=r
      · subst q
        have first := selfcore_counted_M_original_physical_ALL_child_return_shots h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source
        have second := selfcore_counted_M_original_physical_ALL_child_return_shots h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm newSource
        change newG.val.val (.inr newSource.val) (selfcoreNativeOneChildEntry child newPoint r) ↔ (na newSource).val<d at second
        rw [sourceEq] at second
        have tag := selfcore_counted_M_child_transport_ALL_minimum_tags point returned d assignment newPoint newReturn iso fresh source
        change na newSource=assignment source at tag
        rw [tag] at second
        exact first.trans second.symm
      · by_cases arc : primitive.val.val.val child q
        · let physicalTarget : SelfcoreTowerExitTarget primitive.val.val.val (some r) child :=
            ⟨q,arc,fun same => atReturn (Option.some.inj same).symm⟩
          let targetLabels := selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r
          let target := targetLabels.backward physicalTarget
          have targetEq : (targetLabels.forward target).val=q := congrArg Subtype.val (targetLabels.right_inverse physicalTarget)
          have first := selfcore_counted_M_original_physical_ALL_raw_incidence_cells h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source target
          have second := selfcore_counted_M_original_physical_ALL_raw_incidence_cells h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm newSource target
          change oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point (targetLabels.forward target).val) ↔ matrix.val source target at first
          change newG.val.val (.inr newSource.val) (selfcoreNativeOneChildEntry child newPoint (targetLabels.forward target).val) ↔ nm.val newSource target at second
          rw [targetEq] at first
          rw [sourceEq,targetEq] at second
          have cells := selfcore_counted_M_child_transport_ALL_literal_matrix_cells h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh source target
          exact first.trans (cells.symm.trans second.symm)
        · constructor
          · intro edge
            have witnessed := portPrivate_SelfcoreCountedMChildWholePhysicalIso_quotientEdge oldG.val (.inr a) (selfcoreNativeOneChildEntry child point q)
              (by change child≠selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm different) edge
            change primitive.val.val.val child (selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q)) at witnessed
            rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
            exact False.elim (arc witnessed)
          · intro edge
            have witnessed := portPrivate_SelfcoreCountedMChildWholePhysicalIso_quotientEdge newG.val (.inr (labels.forward a)) (selfcoreNativeOneChildEntry child newPoint q)
              (by change child≠selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child newPoint q); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm different) edge
            change primitive.val.val.val child (selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child newPoint q)) at witnessed
            rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
            exact False.elim (arc witnessed)
    · constructor
      · intro edge
        exact False.elim (shooter (portPrivate_SelfcoreCountedMChildWholePhysicalIso_exteriorEligible h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a (selfcoreNativeOneChildEntry child point q)
          (by rw [selfcore_native_one_child_ALL_entries_exact]; exact different) edge))
      · intro edge
        exact False.elim (shooter (shooterIff.mpr (portPrivate_SelfcoreCountedMChildWholePhysicalIso_exteriorEligible h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm (labels.forward a) (selfcoreNativeOneChildEntry child newPoint q)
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
      exact (selfcore_counted_M_original_physical_ALL_internal_child_edges h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a b).trans
        ((selfcore_counted_M_child_transport_ALL_internal_return_edges point returned newPoint newReturn iso fresh a b).trans
          (selfcore_counted_M_original_physical_ALL_internal_child_edges h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm (labels.forward a) (labels.forward b)).symm)
    | inl q =>
      have entry : selfcoreNativeOneChildEntry child point q.val=(.inl q : SelfcoreNativeOneChildCarrier Q child C) := by
        simp only [selfcoreNativeOneChildEntry,dite_eq_right q.property]
      have matched := childExternal a q.val q.property
      rw [← entryCoords] at matched
      exact entry ▸ matched

include root in
noncomputable def selfcoreCountedMChildExpandedBodyLabels :
    LabelIso {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r}
      {a : SelfcoreNativeOneChildCarrier Q child D // a≠selfcoreNativeOneChildEntry child newPoint r} := by
  let labels := selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh
  have entry := selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root r
  refine markedSubtypeLabels labels _ _ ?_
  intro a
  rw [← entry]
  exact ⟨fun different same => different (congrArg labels.forward same),
    fun different same => different (label_iso_injective labels same)⟩

include root in
noncomputable def selfcoreCountedMChildExpandedReturnLabels :
    LabelIso (Option {a : SelfcoreNativeOneChildCarrier Q child C // a≠selfcoreNativeOneChildEntry child point r})
      (Option {a : SelfcoreNativeOneChildCarrier Q child D // a≠selfcoreNativeOneChildEntry child newPoint r}) :=
  let labels := selfcoreCountedMChildExpandedBodyLabels child r point returned newPoint newReturn iso fresh root
  {forward := Option.map labels.forward
   backward := Option.map labels.backward
   left_inverse := by intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
   right_inverse := by intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]}

include root in
noncomputable def selfcoreCountedMChildWholeReturnedGraphIso :
    GraphIso (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (selfcoreCountedMChildRelabeledReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).graph.val := by
  let ng := selfcore_counted_M_child_transport_actual_reverse_guard h child r targets body point primitive returned d assignment previous accepted newBody newPoint newReturn iso fresh
  let na := selfcoreCountedMChildMinimumAssignment point returned d assignment newPoint newReturn iso fresh
  let nm := selfcoreCountedMChildRelabeledMatrix h child r targets point primitive returned d assignment matrix newPoint newReturn iso fresh
  let oldG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm
  let physical := selfcoreCountedMChildExpandedCarrierLabels child point returned newPoint newReturn iso fresh
  let bodyLabels := selfcoreCountedMChildExpandedBodyLabels child r point returned newPoint newReturn iso fresh root
  let optionLabels := selfcoreCountedMChildExpandedReturnLabels child r point returned newPoint newReturn iso fresh root
  let whole := selfcoreCountedMChildWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root
  have oldRep := selfcore_counted_M_actual_return_FULL_physical_graph_representation h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have newRep := selfcore_counted_M_actual_return_FULL_physical_graph_representation h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm
  let oldRoot := selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
    h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let newRoot := selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child newPoint)
    h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  have rootEq : bodyLabels.forward oldRoot=newRoot := by
    apply Subtype.ext
    exact selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root h
  have returnedEq : physical.forward (selfcoreNativeOneChildEntry child point r)=selfcoreNativeOneChildEntry child newPoint r :=
    selfcore_counted_M_child_expanded_ALL_entries child point returned newPoint newReturn iso fresh root r
  refine ⟨optionLabels.forward,optionLabels.backward,optionLabels.left_inverse,optionLabels.right_inverse,?_⟩
  intro a b
  change (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val a b ↔
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets newBody newPoint primitive newReturn d na previous ng nm).graph.val (optionLabels.forward a) (optionLabels.forward b)
  rw [oldRep,newRep]
  cases a with
  | none =>
    cases b with
    | none => exact Iff.rfl
    | some b =>
      change b=oldRoot ↔ bodyLabels.forward b=newRoot
      rw [← rootEq]
      exact ⟨congrArg bodyLabels.forward,label_iso_injective bodyLabels⟩
  | some a =>
    cases b with
    | some b =>
      change oldG.val.val a.val b.val ↔ newG.val.val (physical.forward a.val) (physical.forward b.val)
      exact whole.edge_iff a.val b.val
    | none =>
      change oldG.val.val a.val (selfcoreNativeOneChildEntry child point r) ↔ newG.val.val (physical.forward a.val) (selfcoreNativeOneChildEntry child newPoint r)
      rw [← returnedEq]
      exact whole.edge_iff a.val (selfcoreNativeOneChildEntry child point r)

include root in
theorem selfcore_counted_M_child_WHOLE_physical_ALL_edges (a b) :
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val a b ↔
      (selfcoreCountedMChildRelabeledPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).val.val
        ((selfcoreCountedMChildWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward a) ((selfcoreCountedMChildWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward b) :=
  (selfcoreCountedMChildWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).edge_iff a b

include root in
theorem selfcore_counted_M_child_WHOLE_returned_ALL_edges (a b) :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val a b ↔
      (selfcoreCountedMChildRelabeledReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh).graph.val
        ((selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward a) ((selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward b) :=
  (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).edge_iff a b

include root in
theorem selfcore_counted_M_child_WHOLE_returned_BOTH_inverses :
    (∀ a,(selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).backward ((selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward a)=a) ∧
    (∀ b,(selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward ((selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).backward b)=b) :=
  ⟨(selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).left_inverse,(selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).right_inverse⟩

include root in
theorem selfcore_counted_M_child_WHOLE_returned_fresh :
    (selfcoreCountedMChildWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix newBody newPoint newReturn iso fresh root).forward none=none := rfl

end
end ReducibleFlow.Formal


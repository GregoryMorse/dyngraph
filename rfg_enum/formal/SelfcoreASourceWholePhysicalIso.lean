module
public import SelfcorePhysicalAPrimitiveNormalization
public import SelfcoreCountedARawPhysicalCells
public import SelfcoreCountedAChildWholePhysicalIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public theorem portPrivate_SelfcoreASourceWholePhysicalIso_quotientEdge {V Q : Type} {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (graph : SingleEntryInflationGraph outer label entry)
    (a b : V) (different : label a≠label b) (edge : graph.val a b) : outer (label a) (label b) := by
  rw [← graph.property.2.2.2.2]
  exact ⟨different,a,b,rfl,rfl,edge⟩

section
variable {Q C : Type} (targets : FiniteListing Q) (h child : Q) (different : child≠h)

public noncomputable abbrev portPrivate_SelfcoreASourceWholePhysicalIso_arity := (subtypeListing targets (fun a => a≠h ∧ a≠child)).elements.length+2

noncomputable def selfcoreASourceExpandedCarrierLabels :
    LabelIso (SelfcoreNativeOneChildCarrier Q child C)
      (SelfcoreNativeOneChildCarrier (Fin (portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child)) ⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ C) := by
  let labels := selfcoreASourcePinnedFinLabels targets h child different
  have roles := selfcore_A_source_pinned_Fin_ALL_role_coordinates targets h child different
  let singletons := markedSubtypeLabels labels (fun a => a≠child) (fun a => a≠⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩) (by
    intro a
    rw [← roles.2]
    exact ⟨fun neq same => neq (congrArg labels.forward same),
      fun neq same => neq (label_iso_injective labels same)⟩)
  exact {
    forward := fun a => match a with | .inl a => .inl (singletons.forward a) | .inr a => .inr a
    backward := fun a => match a with | .inl a => .inl (singletons.backward a) | .inr a => .inr a
    left_inverse := by intro a; cases a with
      | inl a => exact congrArg Sum.inl (singletons.left_inverse a)
      | inr a => rfl
    right_inverse := by intro a; cases a with
      | inl a => exact congrArg Sum.inl (singletons.right_inverse a)
      | inr a => rfl }

theorem selfcore_A_source_expanded_carrier_ALL_entries (point : C) (q : Q) :
    (selfcoreASourceExpandedCarrierLabels targets h child different).forward
      (selfcoreNativeOneChildEntry child point q)=
    selfcoreNativeOneChildEntry (⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ : Fin (portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child)) point
      ((selfcoreASourcePinnedFinLabels targets h child different).forward q) := by
  let labels := selfcoreASourcePinnedFinLabels targets h child different
  have role := (selfcore_A_source_pinned_Fin_ALL_role_coordinates targets h child different).2
  by_cases same : q=child
  · subst q
    rw [role]
    simp only [selfcoreNativeOneChildEntry]
    rfl
  · have neq : labels.forward q≠(⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ : Fin (portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child)) := by
      rw [← role]
      exact fun equal => same (label_iso_injective labels equal)
    dsimp only [labels] at neq
    simp only [selfcoreNativeOneChildEntry,dite_eq_right same,dite_eq_right neq]
    rfl

variable (body : FiniteListing C) (point : C) (primitive : FlatMarkedWholeValidGraph Q h child)
  (returned : SelfcoreTowerReturnGraph C point)
  (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun a => primitive.val.val child a)))
    {a : C // returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreASourcePinnedPhysicalGraph :=
  let code := (selfcoreASourcePinnedPrimitiveMatrixLabels targets h child different).forward ⟨primitive,matrix⟩
  selfcoreCountedAOriginalPhysicalGraph (⟨0,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ : Fin (portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child))
    ⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ (finListing _) body point code.fst returned
    (by intro same; have values := congrArg Fin.val same; simp at values) code.snd

noncomputable def selfcoreASourceWholePhysicalGraphIso :
    GraphIso (selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix).val.val
      (selfcoreASourcePinnedPhysicalGraph targets h child different body point primitive returned matrix).val.val := by
  let N := portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child
  let nh : Fin N := ⟨0,by dsimp only [N,portPrivate_SelfcoreASourceWholePhysicalIso_arity]; omega⟩
  let nc : Fin N := ⟨1,by dsimp only [N,portPrivate_SelfcoreASourceWholePhysicalIso_arity]; omega⟩
  have ncd : nc≠nh := by intro same; have values := congrArg Fin.val same; simp [nc,nh] at values
  let code := (selfcoreASourcePinnedPrimitiveMatrixLabels targets h child different).forward ⟨primitive,matrix⟩
  let np := code.fst
  let nm := code.snd
  let oldG := selfcoreCountedAOriginalPhysicalGraph h child targets body point primitive returned different matrix
  let newG := selfcoreCountedAOriginalPhysicalGraph nh nc (finListing N) body point np returned ncd nm
  let labels := selfcoreASourcePinnedFinLabels targets h child different
  let physical := selfcoreASourceExpandedCarrierLabels (C := C) targets h child different
  have roles : labels.forward h=nh ∧ labels.forward child=nc :=
    selfcore_A_source_pinned_Fin_ALL_role_coordinates targets h child different
  have labelCoords : ∀ b,selfcoreNativeOneChildLabel nc (physical.forward b)=labels.forward (selfcoreNativeOneChildLabel child b) := by
    intro b
    cases b with
    | inl q => rfl
    | inr a => exact roles.2.symm
  have entryCoords : ∀ q,physical.forward (selfcoreNativeOneChildEntry child point q)=
      selfcoreNativeOneChildEntry nc point (labels.forward q) :=
    selfcore_A_source_expanded_carrier_ALL_entries targets h child different point
  have primitiveCells : ∀ q z,np.val.val (labels.forward q) (labels.forward z) ↔ primitive.val.val q z :=
    selfcore_A_source_pinned_Fin_FULL_primitive_ALL_edges targets h child different primitive
  have singletonEdges : ∀ q,q≠child → ∀ b,oldG.val.val (selfcoreNativeOneChildEntry child point q) b ↔
      newG.val.val (physical.forward (selfcoreNativeOneChildEntry child point q)) (physical.forward b) := by
    intro q neq b
    have newDifferent : labels.forward q≠nc := by
      rw [← roles.2]
      exact fun same => neq (label_iso_injective labels same)
    have first := selfcore_counted_A_original_physical_ALL_singleton_source_edges h child targets body point primitive returned different matrix q neq b
    have second := selfcore_counted_A_original_physical_ALL_singleton_source_edges nh nc (finListing N) body point np returned ncd nm (labels.forward q) newDifferent (physical.forward b)
    rw [labelCoords,← entryCoords,← entryCoords] at second
    have pointEq : b=selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b) ↔
        physical.forward b=physical.forward (selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b)) :=
      ⟨congrArg physical.forward,label_iso_injective physical⟩
    exact first.trans ((and_congr pointEq (primitiveCells q (selfcoreNativeOneChildLabel child b)).symm).trans second.symm)
  have childExternal : ∀ a q,q≠child → (oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point q) ↔
      newG.val.val (.inr a) (selfcoreNativeOneChildEntry nc point (labels.forward q))) := by
    intro a q neq
    have newDifferent : labels.forward q≠nc := by
      rw [← roles.2]
      exact fun same => neq (label_iso_injective labels same)
    by_cases shooter : returned.graph.val (some a) none
    · let source : {a : C // returned.graph.val (some a) none} := ⟨a,shooter⟩
      by_cases arc : primitive.val.val child q
      · let physicalTarget : SelfcoreTowerExitTarget primitive.val.val none child := ⟨q,arc,by simp⟩
        let targetLabels := selfcorePrimitiveAOutgoingTargetLabels targets primitive.val.val child
        let target := targetLabels.backward physicalTarget
        have targetEq : (targetLabels.forward target).val=q := congrArg Subtype.val (targetLabels.right_inverse physicalTarget)
        let newTarget := (selfcoreASourcePinnedTargetCoordinates targets h child different primitive).forward target
        let newTargetLabels := selfcorePrimitiveAOutgoingTargetLabels (finListing N) np.val.val nc
        have newTargetEq : (newTargetLabels.forward newTarget).val=labels.forward q := by
          have coordinates := selfcore_A_source_pinned_target_ALL_physical_coordinates targets h child different primitive target
          exact coordinates.trans (congrArg labels.forward targetEq)
        have first := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact h child targets body point primitive returned different matrix source target
        have second := selfcore_counted_A_ALL_raw_matrix_physical_cells_exact nh nc (finListing N) body point np returned ncd nm source newTarget
        change oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point (targetLabels.forward target).val) ↔ matrix.val source target at first
        change newG.val.val (.inr a) (selfcoreNativeOneChildEntry nc point (newTargetLabels.forward newTarget).val) ↔ nm.val source newTarget at second
        rw [targetEq] at first
        rw [newTargetEq] at second
        have cells := selfcore_A_source_pinned_primitive_matrix_ALL_physical_cells targets h child different ⟨primitive,matrix⟩ source target
        exact first.trans (cells.symm.trans second.symm)
      · constructor
        · intro edge
          have witnessed := portPrivate_SelfcoreASourceWholePhysicalIso_quotientEdge oldG.val (.inr a) (selfcoreNativeOneChildEntry child point q)
            (by change child≠selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm neq) edge
          change primitive.val.val child (selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q)) at witnessed
          rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
          exact False.elim (arc witnessed)
        · intro edge
          have witnessed := portPrivate_SelfcoreASourceWholePhysicalIso_quotientEdge newG.val (.inr a) (selfcoreNativeOneChildEntry nc point (labels.forward q))
            (by change nc≠selfcoreNativeOneChildLabel nc (selfcoreNativeOneChildEntry nc point (labels.forward q)); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm newDifferent) edge
          have newArc : np.val.val nc (labels.forward q) := by
            change np.val.val nc (selfcoreNativeOneChildLabel nc (selfcoreNativeOneChildEntry nc point (labels.forward q))) at witnessed
            rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
            exact witnessed
          exact False.elim (arc ((primitiveCells child q).mp (roles.2.symm ▸ newArc)))
    · constructor
      · intro edge
        exact False.elim (shooter (selfcore_counted_A_original_physical_ALL_exterior_sources_are_return_shooters h child targets body point primitive returned different matrix a (selfcoreNativeOneChildEntry child point q)
          (by rw [selfcore_native_one_child_ALL_entries_exact]; exact neq) edge))
      · intro edge
        exact False.elim (shooter (selfcore_counted_A_original_physical_ALL_exterior_sources_are_return_shooters nh nc (finListing N) body point np returned ncd nm a (selfcoreNativeOneChildEntry nc point (labels.forward q))
          (by rw [selfcore_native_one_child_ALL_entries_exact]; exact newDifferent) edge))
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
      exact (selfcore_counted_A_original_physical_ALL_internal_child_edges h child targets body point primitive returned different matrix a b).trans
        (selfcore_counted_A_original_physical_ALL_internal_child_edges nh nc (finListing N) body point np returned ncd nm a b).symm
    | inl q =>
      have entry : selfcoreNativeOneChildEntry child point q.val=(.inl q : SelfcoreNativeOneChildCarrier Q child C) := by
        simp only [selfcoreNativeOneChildEntry,dite_eq_right q.property]
      have matched := childExternal a q.val q.property
      rw [← entryCoords] at matched
      exact entry ▸ matched

theorem selfcore_A_source_WHOLE_physical_header_child_body_coordinates :
    (selfcoreASourceWholePhysicalGraphIso targets h child different body point primitive returned matrix).forward
      (selfcoreNativeOneChildEntry child point h)=selfcoreNativeOneChildEntry
        (⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ : Fin (portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child)) point ⟨0,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ ∧
    ∀ a : C,(selfcoreASourceWholePhysicalGraphIso targets h child different body point primitive returned matrix).forward (.inr a)=.inr a := by
  constructor
  · have exactEntry := selfcore_A_source_expanded_carrier_ALL_entries targets h child different point h
    rw [(selfcore_A_source_pinned_Fin_ALL_role_coordinates targets h child different).1] at exactEntry
    exact exactEntry
  · intro a; rfl

variable {D : Type} (newBody : FiniteListing D) (newPoint : D)
  (newReturn : SelfcoreTowerReturnGraph D newPoint)
  (childIso : GraphIso returned.graph.val newReturn.graph.val)
  (fresh : childIso.forward none=none) (root : childIso.forward (some point)=some newPoint)

include root in
noncomputable def selfcoreASourceWholePinnedChildGraphIso :
    GraphIso (selfcoreIndependentCountedAGraph h child targets body point primitive returned different matrix).val
      (selfcoreASourcePinnedPhysicalGraph targets h child different newBody newPoint primitive newReturn
        (selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn childIso fresh)).val.val :=
  (selfcoreCountedAChildWholeNativeGraphIso h child targets body point primitive returned different matrix
    newBody newPoint newReturn childIso fresh root).trans
    (selfcoreASourceWholePhysicalGraphIso targets h child different newBody newPoint primitive newReturn
      (selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn childIso fresh))

include root in
theorem selfcore_A_source_WHOLE_pinned_child_ALL_physical_coordinates :
    (selfcoreASourceWholePinnedChildGraphIso targets h child different body point primitive returned matrix
      newBody newPoint newReturn childIso fresh root).forward (selfcoreNativeOneChildEntry child point h)=
      selfcoreNativeOneChildEntry (⟨1,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ : Fin (portPrivate_SelfcoreASourceWholePhysicalIso_arity targets h child)) newPoint ⟨0,by (try dsimp only [portPrivate_SelfcoreASourceWholePhysicalIso_arity]); omega⟩ ∧
    ∀ a : C,(selfcoreASourceWholePinnedChildGraphIso targets h child different body point primitive returned matrix
      newBody newPoint newReturn childIso fresh root).forward (.inr a)=
      .inr ((selfcoreReturnIsoWholeBodyLabels childIso fresh).forward a) := by
  constructor
  · change (selfcoreASourceWholePhysicalGraphIso targets h child different newBody newPoint primitive newReturn
      (selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn childIso fresh)).forward
      ((selfcoreCountedAChildWholeNativeGraphIso h child targets body point primitive returned different matrix
        newBody newPoint newReturn childIso fresh root).forward (selfcoreNativeOneChildEntry child point h))=_
    rw [(selfcore_counted_A_child_WHOLE_native_header_and_child_entry_coordinates h child targets body point primitive returned different matrix
      newBody newPoint newReturn childIso fresh root).1]
    exact (selfcore_A_source_WHOLE_physical_header_child_body_coordinates targets h child different newBody newPoint primitive newReturn
      (selfcoreCountedAChildRelabeledMatrix h child targets point primitive returned matrix newPoint newReturn childIso fresh)).1
  · intro a; rfl

end
end ReducibleFlow.Formal


module
public import SelfcoreCountedMPhysicalEdgeClauses

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

public theorem portPrivate_SelfcoreMSourceWholePhysicalIso_quotientEdge {V Q : Type} {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (graph : SingleEntryInflationGraph outer label entry)
    (a b : V) (different : label a≠label b) (edge : graph.val a b) : outer (label a) (label b) := by
  rw [← graph.property.2.2.2.2]
  exact ⟨different,a,b,rfl,rfl,edge⟩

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


public theorem portPrivate_SelfcoreMSourceWholePhysicalIso_exteriorEligible (a : C) (b : SelfcoreNativeOneChildCarrier Q child C)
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

public noncomputable abbrev n := (subtypeListing targets (fun a => a≠h ∧ a≠child ∧ a≠r)).elements.length+3
public noncomputable abbrev primitiveFin := selfcoreMSourcePinnedFinPrimitive targets h child r childDifferent returnDifferent returnNotChild primitive

noncomputable def selfcoreMSourcePinnedPhysicalGraph :=
  selfcoreCountedMOriginalPhysicalGraph
    (⟨0,by (try dsimp only [n]); omega⟩ : Fin (n h child r targets)) ⟨1,by (try dsimp only [n]); omega⟩ ⟨2,by (try dsimp only [n]); omega⟩
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (by intro same; have v := congrArg Fin.val same; simp at v)
    (finListing (n h child r targets)) body point
    (primitiveFin h child r childDifferent returnDifferent returnNotChild targets primitive) returned d assignment previous
    (selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted)
    ((selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix)

noncomputable def selfcoreMSourceWholePhysicalGraphIso :
    GraphIso (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      (selfcoreMSourcePinnedPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val := by
  let N := n h child r targets
  let nh : Fin N := ⟨0,by dsimp only [N,n]; omega⟩
  let nc : Fin N := ⟨1,by dsimp only [N,n]; omega⟩
  let nr : Fin N := ⟨2,by dsimp only [N,n]; omega⟩
  have ncd : nc≠nh := by intro same; have v := congrArg Fin.val same; simp [nc,nh] at v
  have nrd : nh≠nr := by intro same; have v := congrArg Fin.val same; simp [nh,nr] at v
  have nrc : nr≠nc := by intro same; have v := congrArg Fin.val same; simp [nr,nc] at v
  let np := primitiveFin h child r childDifferent returnDifferent returnNotChild targets primitive
  let ng := selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted
  let nm := (selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix
  let oldG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newG := selfcoreCountedMOriginalPhysicalGraph nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm
  let labels := selfcoreMSourcePinnedFinLabels targets h child r childDifferent returnDifferent returnNotChild
  let physical := selfcoreMSourceExpandedCarrierLabels (C := C) targets h child r childDifferent returnDifferent returnNotChild
  have roles : labels.forward h=nh ∧ labels.forward child=nc ∧ labels.forward r=nr := selfcore_M_source_pinned_Fin_ALL_role_coordinates targets h child r childDifferent returnDifferent returnNotChild
  have labelCoords : ∀ b,selfcoreNativeOneChildLabel nc (physical.forward b)=labels.forward (selfcoreNativeOneChildLabel child b) := by
    intro b
    cases b with
    | inl q => rfl
    | inr a => exact roles.2.1.symm
  have entryCoords : ∀ q,physical.forward (selfcoreNativeOneChildEntry child point q)=selfcoreNativeOneChildEntry nc point (labels.forward q) :=
    selfcore_M_source_expanded_carrier_ALL_entries targets h child r childDifferent returnDifferent returnNotChild point
  have primitiveCells : ∀ q z,np.val.val.val (labels.forward q) (labels.forward z) ↔ primitive.val.val.val q z := by
    intro q z
    change primitive.val.val.val (labels.backward (labels.forward q)) (labels.backward (labels.forward z)) ↔ primitive.val.val.val q z
    rw [labels.left_inverse,labels.left_inverse]
  have singletonEdges : ∀ q,q≠child → ∀ b,oldG.val.val (selfcoreNativeOneChildEntry child point q) b ↔
      newG.val.val (physical.forward (selfcoreNativeOneChildEntry child point q)) (physical.forward b) := by
    intro q different b
    have newDifferent : labels.forward q≠nc := by
      rw [← roles.2.1]
      exact fun same => different (label_iso_injective labels same)
    have first := selfcore_counted_M_original_physical_ALL_singleton_source_edges h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix q different b
    have second := selfcore_counted_M_original_physical_ALL_singleton_source_edges nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm (labels.forward q) newDifferent (physical.forward b)
    rw [labelCoords,← entryCoords,← entryCoords] at second
    have pointEq : b=selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b) ↔
        physical.forward b=physical.forward (selfcoreNativeOneChildEntry child point (selfcoreNativeOneChildLabel child b)) :=
      ⟨congrArg physical.forward,label_iso_injective physical⟩
    exact first.trans ((and_congr pointEq (primitiveCells q (selfcoreNativeOneChildLabel child b)).symm).trans second.symm)
  have childExternal : ∀ a q,q≠child → (oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point q) ↔
      newG.val.val (.inr a) (selfcoreNativeOneChildEntry nc point (labels.forward q))) := by
    intro a q different
    have newDifferent : labels.forward q≠nc := by
      rw [← roles.2.1]
      exact fun same => different (label_iso_injective labels same)
    by_cases shooter : returned.graph.val (some a) none
    · let source : {a : C // returned.graph.val (some a) none} := ⟨a,shooter⟩
      by_cases atReturn : q=r
      · subst q
        rw [roles.2.2]
        exact (selfcore_counted_M_original_physical_ALL_child_return_shots h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source).trans
          (selfcore_counted_M_original_physical_ALL_child_return_shots nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm source).symm
      · by_cases arc : primitive.val.val.val child q
        · let physicalTarget : SelfcoreTowerExitTarget primitive.val.val.val (some r) child :=
            ⟨q,arc,fun same => atReturn (Option.some.inj same).symm⟩
          let targetLabels := selfcorePrimitiveMOutgoingTargetLabels targets primitive.val.val.val child r
          let target := targetLabels.backward physicalTarget
          have targetEq : (targetLabels.forward target).val=q := congrArg Subtype.val (targetLabels.right_inverse physicalTarget)
          let newTarget := (selfcoreMSourceTargetCoordinates targets h child r childDifferent returnDifferent returnNotChild primitive).forward target
          let newTargetLabels := selfcorePrimitiveMOutgoingTargetLabels (finListing N) np.val.val.val nc nr
          have newTargetEq : (newTargetLabels.forward newTarget).val=labels.forward q := by
            have coordinates := selfcore_M_source_target_coordinates_ALL_physical_targets targets h child r childDifferent returnDifferent returnNotChild primitive target
            exact coordinates.trans (congrArg labels.forward targetEq)
          have first := selfcore_counted_M_original_physical_ALL_raw_incidence_cells h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix source target
          have second := selfcore_counted_M_original_physical_ALL_raw_incidence_cells nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm source newTarget
          change oldG.val.val (.inr a) (selfcoreNativeOneChildEntry child point (targetLabels.forward target).val) ↔ matrix.val source target at first
          change newG.val.val (.inr a) (selfcoreNativeOneChildEntry nc point (newTargetLabels.forward newTarget).val) ↔ nm.val source newTarget at second
          rw [targetEq] at first
          rw [newTargetEq] at second
          have cells := selfcore_M_source_pinned_incidence_ALL_child_target_cells targets h child r childDifferent returnDifferent returnNotChild primitive _ matrix source target
          exact first.trans (cells.symm.trans second.symm)
        · constructor
          · intro edge
            have witnessed := portPrivate_SelfcoreMSourceWholePhysicalIso_quotientEdge oldG.val (.inr a) (selfcoreNativeOneChildEntry child point q)
              (by change child≠selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm different) edge
            change primitive.val.val.val child (selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point q)) at witnessed
            rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
            exact False.elim (arc witnessed)
          · intro edge
            have witnessed := portPrivate_SelfcoreMSourceWholePhysicalIso_quotientEdge newG.val (.inr a) (selfcoreNativeOneChildEntry nc point (labels.forward q))
              (by change nc≠selfcoreNativeOneChildLabel nc (selfcoreNativeOneChildEntry nc point (labels.forward q)); rw [selfcore_native_one_child_ALL_entries_exact]; exact Ne.symm newDifferent) edge
            have newArc : np.val.val.val nc (labels.forward q) := by
              change np.val.val.val nc (selfcoreNativeOneChildLabel nc (selfcoreNativeOneChildEntry nc point (labels.forward q))) at witnessed
              rw [selfcore_native_one_child_ALL_entries_exact] at witnessed
              exact witnessed
            exact False.elim (arc ((primitiveCells child q).mp (roles.2.1.symm ▸ newArc)))
    · constructor
      · intro edge
        exact False.elim (shooter (portPrivate_SelfcoreMSourceWholePhysicalIso_exteriorEligible h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a (selfcoreNativeOneChildEntry child point q)
          (by rw [selfcore_native_one_child_ALL_entries_exact]; exact different) edge))
      · intro edge
        exact False.elim (shooter (portPrivate_SelfcoreMSourceWholePhysicalIso_exteriorEligible nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm a (selfcoreNativeOneChildEntry nc point (labels.forward q))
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
      exact (selfcore_counted_M_original_physical_ALL_internal_child_edges h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix a b).trans
        (selfcore_counted_M_original_physical_ALL_internal_child_edges nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm a b).symm
    | inl q =>
      have entry : selfcoreNativeOneChildEntry child point q.val=(.inl q : SelfcoreNativeOneChildCarrier Q child C) := by
        simp only [selfcoreNativeOneChildEntry,dite_eq_right q.property]
      have matched := childExternal a q.val q.property
      rw [← entryCoords] at matched
      exact entry ▸ matched

noncomputable def selfcoreMSourceWholeReturnedGraphIso :
    GraphIso (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      (selfcoreMSourcePinnedActualReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val := by
  let N := n h child r targets
  let nh : Fin N := ⟨0,by dsimp only [N,n]; omega⟩
  let nc : Fin N := ⟨1,by dsimp only [N,n]; omega⟩
  let nr : Fin N := ⟨2,by dsimp only [N,n]; omega⟩
  have ncd : nc≠nh := by intro same; have v := congrArg Fin.val same; simp [nc,nh] at v
  have nrd : nh≠nr := by intro same; have v := congrArg Fin.val same; simp [nh,nr] at v
  have nrc : nr≠nc := by intro same; have v := congrArg Fin.val same; simp [nr,nc] at v
  let np := primitiveFin h child r childDifferent returnDifferent returnNotChild targets primitive
  let ng := selfcore_M_source_pinned_actual_reverse_guard h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted
  let nm := (selfcoreMSourcePinnedIncidenceLabels targets h child r childDifferent returnDifferent returnNotChild primitive (fun a => ¬ (assignment a).val<d)).forward matrix
  let oldG := selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  let newG := selfcoreCountedMOriginalPhysicalGraph nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm
  let labels := selfcoreMSourcePinnedFinLabels targets h child r childDifferent returnDifferent returnNotChild
  let physical := selfcoreMSourceExpandedCarrierLabels (C := C) targets h child r childDifferent returnDifferent returnNotChild
  have roles : labels.forward h=nh ∧ labels.forward child=nc ∧ labels.forward r=nr := selfcore_M_source_pinned_Fin_ALL_role_coordinates targets h child r childDifferent returnDifferent returnNotChild

  let bodyLabels := selfcoreMSourceExpandedBodyLabels targets h child r childDifferent returnDifferent returnNotChild point
  let optionLabels := selfcoreMSourceExpandedReturnLabels targets h child r childDifferent returnDifferent returnNotChild point
  let whole := selfcoreMSourceWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have oldRep := selfcore_counted_M_actual_return_FULL_physical_graph_representation h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  have newRep := selfcore_counted_M_actual_return_FULL_physical_graph_representation nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm
  let oldRoot := selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
    h r (fun q => q=child) (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)
  let newRoot := selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact nc point)
    nh nr (fun q => q=nc) (selfcorePrimitiveMNativeLevel nh nc nr ncd nrd nrc np)
  have rootEq : bodyLabels.forward oldRoot=newRoot := by
    apply Subtype.ext
    change physical.forward (selfcoreNativeOneChildEntry child point h)=selfcoreNativeOneChildEntry nc point nh
    have entry := selfcore_M_source_expanded_carrier_ALL_entries targets h child r childDifferent returnDifferent returnNotChild point h
    exact entry.trans (congrArg (selfcoreNativeOneChildEntry nc point) roles.1)
  have returnedEq : physical.forward (selfcoreNativeOneChildEntry child point r)=selfcoreNativeOneChildEntry nc point nr := by
    have entry := selfcore_M_source_expanded_carrier_ALL_entries targets h child r childDifferent returnDifferent returnNotChild point r
    exact entry.trans (congrArg (selfcoreNativeOneChildEntry nc point) roles.2.2)
  refine ⟨optionLabels.forward,optionLabels.backward,optionLabels.left_inverse,optionLabels.right_inverse,?_⟩
  intro a b
  change (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val a b ↔
    (selfcoreIndependentCountedReturnStep nh nc nr ncd nrd nrc (finListing N) body point np returned d assignment previous ng nm).graph.val (optionLabels.forward a) (optionLabels.forward b)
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
      change oldG.val.val a.val (selfcoreNativeOneChildEntry child point r) ↔
        newG.val.val (physical.forward a.val) (selfcoreNativeOneChildEntry nc point nr)
      rw [← returnedEq]
      exact whole.edge_iff a.val (selfcoreNativeOneChildEntry child point r)

theorem selfcore_M_source_WHOLE_physical_ALL_edges (a b) :
    (selfcoreCountedMOriginalPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val a b ↔
    (selfcoreMSourcePinnedPhysicalGraph h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).val.val
      ((selfcoreMSourceWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward a)
      ((selfcoreMSourceWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward b) :=
  (selfcoreMSourceWholePhysicalGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).edge_iff a b

theorem selfcore_M_source_WHOLE_actual_return_ALL_edges (a b) :
    (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val a b ↔
    (selfcoreMSourcePinnedActualReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val
      ((selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward a)
      ((selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward b) :=
  (selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).edge_iff a b

theorem selfcore_M_source_WHOLE_actual_return_BOTH_inverses :
    (∀ a,(selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).backward
      ((selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward a)=a) ∧
    (∀ a,(selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward
      ((selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).backward a)=a) :=
  ⟨(selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).left_inverse,
    (selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).right_inverse⟩

theorem selfcore_M_source_WHOLE_actual_return_fresh_coordinate :
    (selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).forward none=none := rfl

theorem selfcore_M_source_WHOLE_actual_pinned_return_relation_exact :
    (selfcoreMSourcePinnedActualReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val=
    selfcoreMSourceExpandedReturnRelation targets h child r childDifferent returnDifferent returnNotChild point
      (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix).graph.val := by
  let iso := selfcoreMSourceWholeReturnedGraphIso h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous accepted matrix
  funext a b
  apply propext
  have edges := iso.edge_iff (iso.backward a) (iso.backward b)
  rw [iso.right_inverse,iso.right_inverse] at edges
  exact edges.symm

end
end ReducibleFlow.Formal



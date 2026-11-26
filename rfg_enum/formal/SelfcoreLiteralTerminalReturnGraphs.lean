module
public import SelfcoreIndependentCountedReturnStep
public import FreshSinkExtension

@[expose] public section

/-! Literal terminal native return graphs. Is keeps every physical return
shooter. FS subset nonemptiness is forced by the actual next-level guard and
incidence coverage; the source's empty subset is not silently removed. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreLiteralIsTerminalReturnGraph {Q : Type} (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r) :
    SelfcoreTowerReturnGraph (LevelReturnSurvivor Q r)
      (levelMarkedOldEntry (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive)) := by
  let native := selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive
  let relation := levelMarkedReturnRelation native
  let iso := levelMarkedReturnGraphIso native
  let survivors := subtypeListing vertices (fun a => a≠r)
  have strong := graph_iso_strong iso native.property.strong
  have valid : T1T2Collapse relation (some (levelMarkedOldEntry native)) := by
    have hu := iso_hu iso (flat_root_hu native.property.flat)
    rw [level_marked_return_iso_entry native] at hu
    exact (finite_collapse_iff_hu (optionListing survivors).elements (optionListing survivors).complete
      (strong (some (levelMarkedOldEntry native)))).mpr hu
  refine ⟨⟨relation,strong,?_,valid⟩,(native.property.physical r rfl).1,?_⟩
  · intro a edge
    exact native.property.loopless (iso.backward a) ((iso.symm.edge_iff a a).mp edge)
  · intro a; exact Iff.rfl

theorem selfcore_actual_guard_and_incidence_force_nonempty_terminal_shooters
    {Q R : Type} (h child r : Q) (childDifferent : child≠h)
    (targets : FiniteListing Q) (outer : Q → Q → Prop) (strong : Strong outer)
    (sources : FiniteListing R) (d : Nat) (assignment : R → Fin (d+1))
    (previous : List (List Nat × Nat))
    (accepted : standaloneValidHeaderSelfcoreReverseGuard
      (([(flatMarkedPhysicalMSourceKey targets outer child r).1,bitValue (levelActualReturnShot outer (some r) child)],
        (flatMarkedPhysicalMSourceKey targets outer child r).2.2)::previous)
      (selectionSize sources.elements (fun a => (assignment a).val<d))=true)
    (matrix : ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets outer child r).2.2) R
      (fun a => ¬ (assignment a).val<d)) : Nonempty R := by
  obtain ⟨a,member,b,_outside,edge⟩ := strong_region_has_exit
    (S := fun a => a=child) (t := child) (h := h) strong rfl (Ne.symm childDifferent)
  have arc : outer child b := member ▸ edge
  by_cases isReturn : b=r
  · have returnArc : outer child r := isReturn ▸ arc
    have shot : levelActualReturnShot outer (some r) child=true := by simp [levelActualReturnShot,returnArc]
    have positive : 0<selectionSize sources.elements (fun a => (assignment a).val<d) := by
      simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,shot,bitValue] at accepted
      omega
    obtain ⟨source,_⟩ := (selection_size_positive_iff_exists sources (fun a => (assignment a).val<d)).mp positive
    exact ⟨source⟩
  · let labels := selfcorePrimitiveMOutgoingTargetLabels targets outer child r
    let target : SelfcoreTowerExitTarget outer (some r) child := ⟨b,arc,fun same => isReturn (Option.some.inj same).symm⟩
    obtain ⟨source,_⟩ := matrix.property.1 (labels.backward target)
    exact ⟨source⟩

noncomputable def selfcoreLiteralFSTerminalReturnGraph {C : Type} (vertices : FiniteListing C) (point : C)
    (graph : FlatStrongGraph C point) (selected : C → Prop) (nonempty : ∃ a,selected a) :
    SelfcoreTowerReturnGraph C point := by
  let relation := entryReturnRelation graph.val point selected
  have strong : Strong relation := entry_return_strong graph.property.1 point nonempty
  have deleted : deleteVertex relation (some point)=
      freshSinkRelation (deleteVertex graph.val point) (fun a => a≠point ∧ selected a) := by
    funext a b
    cases a <;> cases b <;> simp [relation,deleteVertex,entryReturnRelation,hubRelation,freshSinkRelation,and_assoc]
  have flat : Acyclic (deleteVertex relation (some point)) := by
    rw [deleted]
    exact fresh_sink_acyclic graph.property.2.1 _
  have valid : T1T2Collapse relation (some point) :=
    (finite_collapse_iff_hu (optionListing vertices).elements (optionListing vertices).complete (strong (some point))).mpr
      (flat_root_hu flat)
  exact ⟨⟨relation,strong,entry_return_loopless graph.property.2.2 point selected,valid⟩,
    graph.property.1,fun _ => Iff.rfl⟩

noncomputable def selfcoreLiteralIsTerminalShooterLabels {Q : Type} (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r) :
    LabelIso {a : Q // primitive.val.val.val a r}
      {a : LevelReturnSurvivor Q r //
        (selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices primitive).graph.val (some a) none} where
  forward := fun a => ⟨⟨a.val,by
    intro same
    have edge := a.property
    rw [same] at edge
    exact primitive.val.val.property.2.2 r edge⟩,a.property⟩
  backward := fun a => ⟨a.val.val,a.property⟩
  left_inverse := by intro a; apply Subtype.ext; rfl
  right_inverse := by intro a; apply Subtype.ext; apply Subtype.ext; rfl

theorem selfcore_literal_Is_terminal_WHOLE_return_shooter_count_FULL_Q {Q : Type} (h child r : Q)
    (childDifferent : child≠h) (returnDifferent : h≠r) (returnNotChild : r≠child)
    (vertices : FiniteListing Q) (primitive : FlatMarkedWholeIsGraph Q h child r) :
    (subtypeListing (subtypeListing vertices (fun a => a≠r))
      (fun a => (selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices primitive).graph.val (some a) none)).elements.length=
      graphInDegree vertices primitive.val.val.val r := by
  let labels := selfcoreLiteralIsTerminalShooterLabels h child r childDifferent returnDifferent returnNotChild vertices primitive
  have count := bijection_listing_length (selfcoreIsHistogramRows vertices primitive.val.val.val r)
    (subtypeListing (subtypeListing vertices (fun a => a≠r))
      (fun a => (selfcoreLiteralIsTerminalReturnGraph h child r childDifferent returnDifferent returnNotChild vertices primitive).graph.val (some a) none))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.symm.trans (selfcore_Is_histogram_row_count_exact_FULL_Q vertices primitive.val.val.val r)

theorem selfcore_literal_FS_terminal_WHOLE_actual_selected_shooter_count
    {C : Type} (vertices : FiniteListing C) (point : C) (graph : FlatStrongGraph C point)
    (selected : C → Prop) (nonempty : ∃ a,selected a) :
    (subtypeListing vertices (fun a => (selfcoreLiteralFSTerminalReturnGraph vertices point graph selected nonempty).graph.val (some a) none)).elements.length=
      selectionSize vertices.elements selected := by
  change (subtypeListing vertices selected).elements.length=_
  exact selection_size_listing vertices selected

end ReducibleFlow.Formal


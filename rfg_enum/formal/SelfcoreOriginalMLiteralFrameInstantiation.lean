module
public import SelfcoreIndependentMOriginalGraphBridge

@[expose] public section

/-! The original literal one-child graph supplies every M-frame return
relation and shot predicate; singleton rows are derived, not supplied. -/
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


noncomputable def selfcoreOriginalMGraphInLiteralFrame
    (graph : SingleEntryInflationGraph primitive.val.val.val (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point))
    (childReturn : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
        ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩=
      (selfcoreNativeOneChildReturnGraph child point body returned).graph.val)
    (shots : ∀ a : {a : C // returned.graph.val (some a) none},
      graph.val (.inr a.val) (selfcoreNativeOneChildEntry child point r) ↔ (assignment a).val<d) :
  SelfcoreIndependentFixedReturnGraph
    (selfcoreIndependentCountedMOriginalFrame h child r targets body point primitive returned d assignment previous accepted) := by
  let vertices := sumListing (subtypeListing targets (fun q => q≠child)) body
  let entryIn := selfcore_native_one_child_ALL_entries_exact child point
  let childGraph := selfcoreNativeOneChildReturnGraph child point body returned
  let rows := selfcoreNativeOneChildShooterLabels child point body returned
  let data := singleEntryInflationGraphToData entryIn graph
  have relationRecovered := congrArg Subtype.val
    (single_entry_inflation_graph_roundtrip entryIn primitive.val.val.property.2.2 graph)
  change singleEntryInflationRelation data=graph.val at relationRecovered
  have strong : Strong graph.val := by
    have assembled := single_entry_inflation_strong data entryIn primitive.val.val.property.2.2 primitive.val.val.property.1
    rw [relationRecovered] at assembled
    exact assembled
  refine ⟨graph,?_,?_⟩
  · intro q
    by_cases isChild : q=child
    · subst q
      simpa [selfcoreIndependentCountedMOriginalFrame,selfcorePhysicalBranchNativeFrame,
        selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns] using childReturn
    · have singleton := selfcore_native_one_child_ALL_other_cells_are_singletons child point q isChild
      have exterior : ∃ b : SelfcoreNativeOneChildCarrier Q child C,selfcoreNativeOneChildLabel child b≠q := by
        refine ⟨.inr point,?_⟩
        exact Ne.symm isChild
      simp only [selfcoreIndependentCountedMOriginalFrame,selfcorePhysicalBranchNativeFrame,
        selfcoreIndependentOneChildFrame,selfcoreIndependentOneChildReturns,dite_eq_right isChild]
      funext a b
      apply propext
      cases a with
      | none =>
        cases b with
        | none => exact Iff.rfl
        | some b => exact Iff.rfl
      | some a =>
        cases b with
        | none =>
          change (∃ b : SelfcoreNativeOneChildCarrier Q child C,selfcoreNativeOneChildLabel child b≠q ∧ graph.val a.val b) ↔ True
          constructor
          · intro _; trivial
          · intro _
            obtain ⟨outside,notMember⟩ := exterior
            obtain ⟨_source,member,target,notTarget,edge⟩ := strong_region_has_exit
              (S := fun b => selfcoreNativeOneChildLabel child b=q) (t := a.val) (h := outside)
              strong a.property notMember
            have same := (singleton _ member).trans (singleton a.val a.property).symm
            exact ⟨target,notTarget,same ▸ edge⟩
        | some b =>
          change graph.val a.val b.val ↔ False
          have same := (singleton a.val a.property).trans (singleton b.val b.property).symm
          exact ⟨fun edge => graph.property.1 b.val (same ▸ edge),False.elim⟩
  · intro q a s retEq
    have sr : s=r := Option.some.inj retEq.symm
    subst s
    by_cases isChild : q=child
    · subst q
      simp only [selfcoreIndependentCountedMOriginalFrame,selfcorePhysicalBranchNativeFrame,
        selfcoreIndependentOneChildFrame,ite_true]
      change (graph.val a.val (selfcoreNativeOneChildEntry child point r) ∧ child≠r) ↔
        selfcorePhysicalBranchAbove entryIn child childGraph rows d assignment a.val
      constructor
      · rintro ⟨edge,_⟩
        let original := (selfcoreNativeOneChildCellLabels child).backward a
        have coordinate : .inr original=a.val := congrArg Subtype.val
          ((selfcoreNativeOneChildCellLabels child).right_inverse a)
        have physical : graph.val (.inr original) (selfcoreNativeOneChildEntry child point r) := coordinate.symm ▸ edge
        have eligible := selfcore_original_M_physical_return_arc_is_actual_child_shooter
          child r returnNotChild body point primitive.val.val.val returned graph childReturn original physical
        refine ⟨⟨original,eligible⟩,?_,(shots ⟨original,eligible⟩).mp physical⟩
        exact coordinate
      · rintro ⟨source,same,optional⟩
        have physical := (shots source).mpr optional
        exact ⟨same ▸ physical,Ne.symm returnNotChild⟩
    · simp only [selfcoreIndependentCountedMOriginalFrame,selfcorePhysicalBranchNativeFrame,
        selfcoreIndependentOneChildFrame,ite_eq_right isChild]
      change (graph.val a.val (selfcoreNativeOneChildEntry child point r) ∧ q≠r) ↔
        ∃ s,(some r : Option Q)=some s ∧ primitive.val.val.val q s
      constructor
      · rintro ⟨edge,different⟩
        have arc := data.outgoing_supported a.val r ⟨(fun same => different (a.property.symm.trans same)),edge⟩
        rw [a.property] at arc
        exact ⟨r,rfl,arc⟩
      · rintro ⟨s,same,arc⟩
        have sr : s=r := Option.some.inj same.symm
        subst s
        obtain ⟨source,member,different,edge⟩ := data.outgoing_covered q r arc
        have equal := (selfcore_native_one_child_ALL_other_cells_are_singletons child point q isChild source member).trans
          (selfcore_native_one_child_ALL_other_cells_are_singletons child point q isChild a.val a.property).symm
        exact ⟨equal ▸ edge,member ▸ different⟩

variable
    (graph : SingleEntryInflationGraph primitive.val.val.val (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point))
    (childReturn : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
        ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩=
      (selfcoreNativeOneChildReturnGraph child point body returned).graph.val)
    (shots : ∀ a : {a : C // returned.graph.val (some a) none},
      graph.val (.inr a.val) (selfcoreNativeOneChildEntry child point r) ↔ (assignment a).val<d)

noncomputable def selfcoreOriginalMExtractRawFromPhysicalGraph :
    ExitLiftEdges (Fin (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2)
      {a : C // returned.graph.val (some a) none} (fun a => ¬ (assignment a).val<d) := by
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    child r returnNotChild body point primitive.val.val.val returned graph childReturn d
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 assignment shots previous
  let original := selfcoreOriginalMGraphInLiteralFrame h child r returnNotChild targets body point
    primitive returned d assignment previous guarded graph childReturn shots
  exact (selfcoreIndependentMOriginalGraphLabels h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous guarded).forward original

theorem selfcore_original_M_extracted_raw_actual_NATIVE_return_ALL_cells_NO_assumed_guard :
  let guarded := selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    child r returnNotChild body point primitive.val.val.val returned graph childReturn d
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).1
    (flatMarkedPhysicalMSourceKey targets primitive.val.val.val child r).2.2 assignment shots previous
  (selfcoreIndependentCountedReturnStep h child r childDifferent returnDifferent returnNotChild
    targets body point primitive returned d assignment previous guarded
    (selfcoreOriginalMExtractRawFromPhysicalGraph h child r childDifferent returnDifferent returnNotChild
      targets body point primitive returned d assignment previous graph childReturn shots)).graph.val=
    entryReturnRelation (inducedRelation graph.val
      (fun a => a≠selfcoreNativeOneChildEntry child point r))
      (selfcoreNativeExpandedReturnBodyRoot (selfcore_native_one_child_ALL_entries_exact child point)
        h r (fun q => q=child)
        (selfcorePrimitiveMNativeLevel h child r childDifferent returnDifferent returnNotChild primitive))
      (fun a => graph.val a.val (selfcoreNativeOneChildEntry child point r)) := by
  intro guarded
  let original := selfcoreOriginalMGraphInLiteralFrame h child r returnNotChild targets body point
    primitive returned d assignment previous guarded graph childReturn shots
  exact selfcore_independent_M_original_extract_actual_NATIVE_return_ALL_cells
    h child r childDifferent returnDifferent returnNotChild targets body point primitive returned d assignment previous guarded original

end
end ReducibleFlow.Formal


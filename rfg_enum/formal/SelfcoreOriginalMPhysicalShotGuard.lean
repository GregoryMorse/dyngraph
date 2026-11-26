module
public import SelfcoreIndependentAOriginalGraphBridge

@[expose] public section

/-! The literal M guard is derived from the original quotient arcs and actual
physical return shots. It is not a caller-supplied code-correctness premise. -/
namespace ReducibleFlow.Formal
open Classical

theorem selfcore_original_M_physical_return_arc_is_actual_child_shooter
    {Q C : Type} (child r : Q) (returnNotChild : r≠child)
    (body : FiniteListing C) (point : C) (outer : Q → Q → Prop)
    (returned : SelfcoreTowerReturnGraph C point)
    (graph : SingleEntryInflationGraph outer (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point))
    (childReturn : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
        ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩=
      (selfcoreNativeOneChildReturnGraph child point body returned).graph.val)
    (a : C) (edge : graph.val (.inr a) (selfcoreNativeOneChildEntry child point r)) :
  returned.graph.val (some a) none := by
  have physical : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
      ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩
      (some ((selfcoreNativeOneChildCellLabels child).forward a)) none := by
    refine ⟨selfcoreNativeOneChildEntry child point r,?_,edge⟩
    change selfcoreNativeOneChildLabel child (selfcoreNativeOneChildEntry child point r)≠child
    rw [selfcore_native_one_child_ALL_entries_exact child point r]
    exact returnNotChild
  rw [childReturn] at physical
  exact (selfcore_native_one_child_WHOLE_return_graph_body_and_shooters_exact child point body returned).2 a |>.mp physical

theorem selfcore_original_M_literal_reverse_guard_from_ALL_physical_arcs
    {Q C : Type} (child r : Q) (returnNotChild : r≠child)
    (body : FiniteListing C) (point : C) (outer : Q → Q → Prop)
    (returned : SelfcoreTowerReturnGraph C point)
    (graph : SingleEntryInflationGraph outer (selfcoreNativeOneChildLabel (C := C) child)
      (selfcoreNativeOneChildEntry child point))
    (childReturn : returnRelation graph.val (fun a => selfcoreNativeOneChildLabel child a=child)
        ⟨selfcoreNativeOneChildEntry child point child,selfcore_native_one_child_ALL_entries_exact child point child⟩=
      (selfcoreNativeOneChildReturnGraph child point body returned).graph.val)
    (d q t : Nat) (assignment : {a : C // returned.graph.val (some a) none} → Fin (d+1))
    (shots : ∀ a : {a : C // returned.graph.val (some a) none},
      graph.val (.inr a.val) (selfcoreNativeOneChildEntry child point r) ↔ (assignment a).val<d)
    (previous : List (List Nat × Nat)) :
  standaloneValidHeaderSelfcoreReverseGuard
    (([q,bitValue (levelActualReturnShot outer (some r) child)],t)::previous)
    (selectionSize (subtypeListing body (fun a => returned.graph.val (some a) none)).elements
      (fun a => (assignment a).val<d))=true := by
  have shotExists : levelActualReturnShot outer (some r) child=true ↔
      ∃ a : {a : C // returned.graph.val (some a) none},(assignment a).val<d := by
    constructor
    · intro shot
      obtain ⟨s,equal,arc⟩ := of_decide_eq_true shot
      have sr : s=r := Option.some.inj equal.symm
      subst s
      let data := singleEntryInflationGraphToData (selfcore_native_one_child_ALL_entries_exact child point) graph
      obtain ⟨a,member,_different,edge⟩ := data.outgoing_covered child r arc
      cases a with
      | inl native => exact False.elim (native.property member)
      | inr original =>
        have shooter := selfcore_original_M_physical_return_arc_is_actual_child_shooter
          child r returnNotChild body point outer returned graph childReturn original edge
        exact ⟨⟨original,shooter⟩,(shots ⟨original,shooter⟩).mp edge⟩
    · rintro ⟨a,retained⟩
      have edge := (shots a).mpr retained
      let data := singleEntryInflationGraphToData (selfcore_native_one_child_ALL_entries_exact child point) graph
      have arc : outer child r := data.outgoing_supported (.inr a.val) r ⟨Ne.symm returnNotChild,edge⟩
      exact decide_eq_true ⟨r,rfl,arc⟩
  have positive := selection_size_positive_iff_exists
    (subtypeListing body (fun a => returned.graph.val (some a) none)) (fun a => (assignment a).val<d)
  by_cases shot : levelActualReturnShot outer (some r) child=true
  · have witnessed :=  shotExists.mp shot
    simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,
      shot,bitValue,positive,witnessed]
  · have noShot : levelActualReturnShot outer (some r) child=false := by
      cases found : levelActualReturnShot outer (some r) child <;> simp_all
    have absent : ¬ ∃ a : {a : C // returned.graph.val (some a) none},(assignment a).val<d :=
      fun witnessed => shot (shotExists.mpr witnessed)
    simp [standaloneValidHeaderSelfcoreReverseGuard,standaloneValidHeaderSelfcoreContextPreviousShot,
      noShot,bitValue,positive,absent]

end ReducibleFlow.Formal


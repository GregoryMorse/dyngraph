module
public import FlatMarkedLimboCount
public import FocusStructure

@[expose] public section

/-! Actual FMM shell peeling: the h-SCC after deleting the current portal
is a genuine smaller flat-strong graph, and its next physical mark is valid.
No recursive-core validity or termination premise is supplied. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

noncomputable def flatMarkedFocusCore {E : V → V → Prop} {h x : V}
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E) (different : x ≠ h) :
    FlatStrongGraph {v // DeletedSCC E x h v} ⟨h, Ne.symm different, sameSCC_refl _ h⟩ := by
  let root : {v // DeletedSCC E x h v} := ⟨h, Ne.symm different, sameSCC_refl _ h⟩
  refine ⟨inducedRelation E (DeletedSCC E x h), ?_, ?_, ?_⟩
  · intro a b
    exact (reach_induced_iff a b).mpr (deleted_scc_strong a.property b.property)
  · intro a b edge back
    have first : a.val ≠ h := fun same => edge.1 (Subtype.ext same)
    have second : b.val ≠ h := fun same => edge.2.1 (Subtype.ext same)
    have project : ∀ a b : {v // DeletedSCC E x h v},
        deleteVertex (inducedRelation E (DeletedSCC E x h)) root a b →
        deleteVertex E h a.val b.val := by
      intro a b edge
      exact ⟨fun same => edge.1 (Subtype.ext same), fun same => edge.2.1 (Subtype.ext same), edge.2.2⟩
    exact flat a.val b.val ⟨first, second, edge.2.2⟩ (reach_map Subtype.val project back)
  · intro a edge
    exact loopless a.val edge

theorem flat_marked_focus_core_next_valid (vertices : FiniteListing V) {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) :
    T1T2Collapse (flatMarkedFocusCore flat loopless focus.1).val
      ⟨e, cone_focus_root_scc strong flat focus⟩ := by
  let region := DeletedSCC E x h
  let mark : {v // region v} := ⟨e, cone_focus_root_scc strong flat focus⟩
  have flow : FlowOn E region e := fun v member => deleted_scc_strong mark.property member
  have hu : HUreducible (inside E region) e :=
    hu_under_deletion (fun _ _ edge => edge.2.2) (collapse_hu valid)
  exact region_standalone_collapse vertices.elements (fun v _ => vertices.complete v) mark flow hu

/-- The actual recursive carrier strictly shrinks at EVERY peel, including
when the next focus is the original entry h (the terminal FS branch). -/
theorem flat_marked_focus_core_population_strict (vertices : FiniteListing V) (E : V → V → Prop) (h x : V) :
    (subtypeListing vertices (DeletedSCC E x h)).elements.length < vertices.elements.length := by
  rw [selection_size_listing]
  have removed : 0 < selectionSize vertices.elements (fun v => ¬ DeletedSCC E x h v) :=
    (selection_size_positive_iff_exists vertices _).mpr ⟨x, fun member => member.1 rfl⟩
  have split := selection_size_complement vertices.elements (DeletedSCC E x h)
  omega

/-- A valid literal flat marked graph supplies the ACTUAL next portal,
its smaller physical flat-strong core, and standalone validity at that mark. -/
theorem flat_marked_actual_focus_peel_exists (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (different : x ≠ h) (valid : T1T2Collapse graph.val x) :
    ∃ e, ∃ focus : ConeFocus graph.val h x e,
      T1T2Collapse (flatMarkedFocusCore graph.property.2.1 graph.property.2.2 different).val
        ⟨e, cone_focus_root_scc graph.property.1 graph.property.2.1 focus⟩ ∧
      (subtypeListing vertices (DeletedSCC graph.val x h)).elements.length < vertices.elements.length := by
  obtain ⟨e, focus, nextValid⟩ := valid_header_has_valid_focus vertices.elements vertices.complete
    graph.property.1 graph.property.2.1 different valid
  exact ⟨e, focus, flat_marked_focus_core_next_valid vertices graph.property.1 graph.property.2.1
    graph.property.2.2 focus nextValid, flat_marked_focus_core_population_strict vertices graph.val h x⟩

end ReducibleFlow.Formal


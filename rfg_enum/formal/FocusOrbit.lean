module
public import FocusLocal

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem focus_path_valid_backward {E : V → V → Prop} {h x y : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (path : Reach (ConeFocus E h) x y) : T1T2Collapse E y → T1T2Collapse E x := by
  induction path with
  | refl => exact id
  | @tail a b _ focus ih =>
      intro valid
      exact ih (valid_focus_header vertices complete strong flat focus valid)

theorem valid_header_focus_reaches_root {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (valid : T1T2Collapse E x) : Reach (ConeFocus E h) x h := by
  have wf := finite_acyclic_wellFounded vertices complete
    (acyclic_reverse (strict_reach_acyclic (deleteVertex E h)))
  have terminate : ∀ v, T1T2Collapse E v → Reach (ConeFocus E h) v h := by
    intro v
    apply wf.induction v
    intro a ih atA
    classical
    by_cases root : a = h
    · subst a
      exact .refl
    · obtain ⟨e, focus, atE⟩ := valid_header_has_valid_focus vertices complete strong flat root atA
      by_cases nextRoot : e = h
      · subst e
        exact reach_edge focus
      · exact reach_trans (reach_edge focus)
          (ih e (flat_focus_strict_forward strong flat focus nextRoot) atE)
  exact terminate x valid

theorem flat_focus_orbit_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) :
    T1T2Collapse E x ↔ Reach (ConeFocus E h) x h :=
  ⟨valid_header_focus_reaches_root vertices complete strong flat,
    fun path => focus_path_valid_backward vertices complete strong flat path
      (flat_root_reducible vertices complete (strong h) flat)⟩

/-- The focus is a partial deterministic map. No default edge is inserted
when a cone has no unique escape target, including at the terminal root. -/
noncomputable def FocusNext (E : V → V → Prop) (h x : V) : Option V := by
  classical
  exact if available : ∃ e, ConeFocus E h x e then some (Classical.choose available) else none

theorem focus_next_eq_some_iff (E : V → V → Prop) (h x e : V) :
    FocusNext E h x = some e ↔ ConeFocus E h x e := by
  classical
  by_cases available : ∃ e, ConeFocus E h x e
  · rw [FocusNext, dif_pos available]
    constructor
    · intro same
      exact Option.some.inj same ▸ Classical.choose_spec available
    · intro focus
      exact congrArg some (cone_focus_unique (Classical.choose_spec available) focus)
  · rw [FocusNext, dif_neg available]
    constructor
    · intro impossible
      cases impossible
    · intro focus
      exact False.elim (available ⟨e, focus⟩)

theorem focus_next_root_none (E : V → V → Prop) (h : V) : FocusNext E h h = none := by
  classical
  have absent : ¬ ∃ e, ConeFocus E h h e := fun ⟨_, focus⟩ => focus.1 rfl
  rw [FocusNext, dif_neg absent]

noncomputable def FocusIterate (E : V → V → Prop) (h : V) : Nat → V → Option V
  | 0, x => some x
  | n + 1, x => (FocusIterate E h n x).bind (FocusNext E h)

theorem focus_reach_iterate_iff {E : V → V → Prop} {h x y : V} :
    Reach (ConeFocus E h) x y ↔ ∃ steps, FocusIterate E h steps x = some y := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨0, rfl⟩
    | @tail a b _ focus ih =>
        obtain ⟨steps, previous⟩ := ih
        refine ⟨steps + 1, ?_⟩
        rw [FocusIterate, previous]
        exact (focus_next_eq_some_iff E h a b).mpr focus
  · rintro ⟨steps, output⟩
    induction steps generalizing y with
    | zero =>
        have same : x = y := Option.some.inj output
        exact same ▸ Reach.refl
    | succ steps ih =>
        cases previous : FocusIterate E h steps x with
        | none =>
            simp only [FocusIterate, previous, Option.bind_none] at output
            cases output
        | some a =>
            have next : FocusNext E h a = some y := by
              simpa only [FocusIterate, previous, Option.bind_some] using output
            exact .tail (ih previous) ((focus_next_eq_some_iff E h a y).mp next)

theorem flat_focus_iteration_iff {E : V → V → Prop} {h x : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) :
    T1T2Collapse E x ↔ ∃ steps, FocusIterate E h steps x = some h :=
  (flat_focus_orbit_iff vertices complete strong flat).trans focus_reach_iterate_iff

end ReducibleFlow.Formal


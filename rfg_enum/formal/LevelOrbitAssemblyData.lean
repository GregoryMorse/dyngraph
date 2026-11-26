module
public import LevelOrbitAssemblyCollapse
public import LevelAssemblyStructure

@[expose] public section

/-! Extract quotient-level edge data from the actual graph. The focus
choice is a mathematical specification; free and direct arcs are literal. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def levelOrbitFocusTarget {E : V → V → Prop} {h : V} {seeds : V → Prop} :
    Option (LevelOrbitConeRoot E h seeds) → V
  | none => h
  | some x => x.val

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

include vertices complete strong flat seedValid

theorem level_orbit_selected_focus_exists (x : LevelOrbitConeRoot E h seeds) :
    ∃ target : Option (LevelOrbitConeRoot E h seeds),
      ConeFocus E h x.val (levelOrbitFocusTarget target) := by
  obtain ⟨e, focus, atRoot | selected⟩ :=
    level_maximal_orbit_cone_has_focus vertices complete strong flat seedValid x.property
  · subst e
    exact ⟨none, focus⟩
  · exact ⟨some ⟨e, selected⟩, focus⟩

noncomputable def levelOrbitSelectedFocus (x : LevelOrbitConeRoot E h seeds) :
    Option (LevelOrbitConeRoot E h seeds) :=
  Classical.choose (level_orbit_selected_focus_exists vertices complete strong flat seedValid x)

theorem level_orbit_selected_focus_spec (x : LevelOrbitConeRoot E h seeds) :
    ConeFocus E h x.val (levelOrbitFocusTarget
      (levelOrbitSelectedFocus vertices complete strong flat seedValid x)) :=
  Classical.choose_spec (level_orbit_selected_focus_exists vertices complete strong flat seedValid x)

theorem level_orbit_selected_focus_some_iff (x y : LevelOrbitConeRoot E h seeds) :
    levelOrbitSelectedFocus vertices complete strong flat seedValid x = some y ↔
      ConeFocus E h x.val y.val := by
  have actual := level_orbit_selected_focus_spec vertices complete strong flat seedValid x
  constructor
  · intro same
    simpa only [same, levelOrbitFocusTarget] using actual
  · intro focus
    cases next : levelOrbitSelectedFocus vertices complete strong flat seedValid x with
    | none =>
        have atRoot : ConeFocus E h x.val h := by
          simpa only [next, levelOrbitFocusTarget] using actual
        exact False.elim (y.property.1.1 (cone_focus_unique focus atRoot))
    | some z =>
        have atZ : ConeFocus E h x.val z.val := by
          simpa only [next, levelOrbitFocusTarget] using actual
        exact congrArg some (Subtype.ext (cone_focus_unique atZ focus))

theorem level_orbit_selected_focus_none_iff (x : LevelOrbitConeRoot E h seeds) :
    levelOrbitSelectedFocus vertices complete strong flat seedValid x = none ↔
      ConeFocus E h x.val h := by
  have actual := level_orbit_selected_focus_spec vertices complete strong flat seedValid x
  constructor
  · intro same
    simpa only [same, levelOrbitFocusTarget] using actual
  · intro focus
    cases next : levelOrbitSelectedFocus vertices complete strong flat seedValid x with
    | none => rfl
    | some y =>
        have atY : ConeFocus E h x.val y.val := by
          simpa only [next, levelOrbitFocusTarget] using actual
        exact False.elim (y.property.1.1 (cone_focus_unique atY focus))

noncomputable def levelOrbitAssemblyData :
    LevelAssemblyData (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds) where
  focus := levelOrbitSelectedFocus vertices complete strong flat seedValid
  freeEdges := fun a node => E a.val (levelOrbitAssemblyRepresentative (some node))
  direct := fun node => E h (levelOrbitAssemblyRepresentative (some node))

theorem level_orbit_assembly_focus_iff (x y : LevelOrbitConeRoot E h seeds) :
    levelFocusRelation (levelOrbitAssemblyData vertices complete strong flat seedValid) x y ↔
      ConeFocus E h x.val y.val :=
  level_orbit_selected_focus_some_iff vertices complete strong flat seedValid x y

theorem level_orbit_assembly_focus_exit_iff (x : LevelOrbitConeRoot E h seeds) :
    (levelOrbitAssemblyData vertices complete strong flat seedValid).focus x = none ↔
      ConeFocus E h x.val h :=
  level_orbit_selected_focus_none_iff vertices complete strong flat seedValid x

theorem level_orbit_assembly_free_edge_iff (a : LevelOrbitFreeLabel E h seeds)
    (node : Sum (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)) :
    (levelOrbitAssemblyData vertices complete strong flat seedValid).freeEdges a node ↔
      E a.val (levelOrbitAssemblyRepresentative (some node)) := Iff.rfl

theorem level_orbit_assembly_direct_edge_iff
    (node : Sum (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)) :
    (levelOrbitAssemblyData vertices complete strong flat seedValid).direct node ↔
      E h (levelOrbitAssemblyRepresentative (some node)) := Iff.rfl

end ReducibleFlow.Formal


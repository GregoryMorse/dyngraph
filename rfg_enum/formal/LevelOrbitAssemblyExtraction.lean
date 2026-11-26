module
public import LevelOrbitAssemblyCoverage

@[expose] public section

/-! One direction of the marked-level decomposition: the actual graph
canonically supplies an assembly satisfying the original definition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitAssemblyData vertices complete strong flat seedValid

theorem level_orbit_assembly_focus_acyclic : Acyclic (levelFocusRelation data) := by
  intro x y edge back
  have focus : LevelOrbitConeFocusArc x y :=
    (level_orbit_assembly_focus_iff vertices complete strong flat seedValid x y).mp edge
  have path : Reach (LevelOrbitConeFocusArc (E := E) (h := h) (seeds := seeds)) y x :=
    reach_mono (fun a b arc =>
      (level_orbit_assembly_focus_iff vertices complete strong flat seedValid a b).mp arc) back
  exact level_orbit_cone_focus_arcs_acyclic strong flat x y focus path

theorem level_orbit_assembly_free_acyclic : Acyclic (levelFreeRelation data) := by
  intro a b edge back
  have original : Reach (deleteVertex E h) b.val a.val := by
    clear edge
    induction back with
    | refl => exact .refl
    | @tail x y _ step ih => exact .tail ih ⟨x.property.1, y.property.1, step⟩
  exact flat a.val b.val ⟨a.property.1, b.property.1, edge⟩ original

theorem level_orbit_assembly_unseeded_targeted :
    ∀ x : LevelOrbitConeRoot E h seeds, ¬ seeds x.val → ∃ y, (data).focus y = some x := by
  intro x unseeded
  obtain ⟨y, selected, _, focus⟩ := level_unseeded_orbit_cone_focus_targeted
    vertices complete strong flat seedValid x.property unseeded
  exact ⟨⟨y, selected⟩,
    (level_orbit_selected_focus_some_iff vertices complete strong flat seedValid ⟨y, selected⟩ x).mpr
      focus⟩

/-- The physical free return has no outgoing arc to a non-entry label.
This literal graph condition implies the return clause of the assembly;
the other clauses have already been derived from the graph. -/
theorem level_orbit_assembly_spec (ret : Option (LevelOrbitFreeLabel E h seeds))
    (returnOnlyRoot : ∀ r, ret = some r → ∀ v, v ≠ h → ¬ E r.val v) :
    LevelAssemblySpec data (fun x => seeds x.val) ret := by
  refine ⟨level_orbit_assembly_focus_acyclic vertices complete strong flat seedValid,
    level_orbit_assembly_free_acyclic vertices complete strong flat seedValid, ?_,
    level_orbit_assembly_unseeded_targeted vertices complete strong flat seedValid,
    level_orbit_assembly_cone_avoid_coverage vertices complete strong flat seedValid⟩
  intro r returned node
  cases node with
  | inl x => exact returnOnlyRoot r returned x.val x.property.1.1
  | inr f => exact returnOnlyRoot r returned f.val f.property.1

theorem level_orbit_assembly_spec_no_free_return :
    LevelAssemblySpec data (fun x => seeds x.val) none :=
  level_orbit_assembly_spec vertices complete strong flat seedValid none
    (fun _ impossible => by cases impossible)

noncomputable def levelOrbitExtractedAssembly (ret : Option (LevelOrbitFreeLabel E h seeds))
    (returnOnlyRoot : ∀ r, ret = some r → ∀ v, v ≠ h → ¬ E r.val v) :
    LevelAssembly (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)
      (fun x => seeds x.val) ret :=
  ⟨data, level_orbit_assembly_spec vertices complete strong flat seedValid ret returnOnlyRoot⟩

noncomputable def levelOrbitExtractedAssemblyNoFreeReturn :
    LevelAssembly (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)
      (fun x => seeds x.val) none :=
  ⟨data, level_orbit_assembly_spec_no_free_return vertices complete strong flat seedValid⟩

theorem level_orbit_assembly_fed_acyclic : Acyclic (levelFedRelation data) :=
  level_fed_acyclic
    (level_orbit_assembly_focus_acyclic vertices complete strong flat seedValid)
    (level_orbit_assembly_free_acyclic vertices complete strong flat seedValid)

end ReducibleFlow.Formal


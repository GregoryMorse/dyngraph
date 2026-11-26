module
public import LevelOrbitAssemblyExtraction

@[expose] public section

/-! The optional physical return is retained as an assembly free exactly
when no selected cone absorbs it. An absorbing cone is forced to exit. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelOrbitAssemblyFreeReturn (E : V → V → Prop) (h : V)
    (seeds : V → Prop) (ret : Option V) : Option (LevelOrbitFreeLabel E h seeds) := by
  classical
  exact ret.bind (fun r => if free : LevelOrbitFree E h seeds r then some ⟨r, free⟩ else none)

theorem level_orbit_assembly_free_return_some_iff {E : V → V → Prop} {h : V}
    {seeds : V → Prop} (ret : Option V) (f : LevelOrbitFreeLabel E h seeds) :
    levelOrbitAssemblyFreeReturn E h seeds ret = some f ↔ ret = some f.val := by
  classical
  cases ret with
  | none => simp [levelOrbitAssemblyFreeReturn]
  | some r =>
      simp only [levelOrbitAssemblyFreeReturn, Option.bind_some, Option.some.injEq]
      by_cases free : LevelOrbitFree E h seeds r
      · rw [dite_eq_left free]
        simp only [Option.some.injEq]
        exact ⟨congrArg Subtype.val, fun same => Subtype.ext same⟩
      · rw [dite_eq_right free]
        constructor
        · intro impossible
          cases impossible
        · intro same
          exact False.elim (free (same.symm ▸ f.property))

theorem level_orbit_assembly_free_return_none_iff {E : V → V → Prop} {h : V}
    {seeds : V → Prop} (ret : Option V)
    (nonroot : ∀ r, ret = some r → r ≠ h) :
    levelOrbitAssemblyFreeReturn E h seeds ret = none ↔
      ret = none ∨ ∃ r, ret = some r ∧ LevelOrbitConeCovered E h seeds r := by
  classical
  cases ret with
  | none => simp only [levelOrbitAssemblyFreeReturn, Option.bind_none, true_or, eq_self]
  | some r =>
      have different := nonroot r rfl
      simp only [levelOrbitAssemblyFreeReturn, Option.bind_some, Option.some.injEq,
        reduceCtorEq, false_or]
      by_cases covered : LevelOrbitConeCovered E h seeds r
      · have notFree : ¬ LevelOrbitFree E h seeds r := fun free => free.2 covered
        rw [dite_eq_right notFree]
        exact ⟨fun _ => ⟨r, rfl, covered⟩, fun _ => rfl⟩
      · rw [dite_eq_left (show LevelOrbitFree E h seeds r from ⟨different, covered⟩)]
        constructor
        · intro impossible
          cases impossible
        · rintro ⟨s, same, hit⟩
          subst s
          exact False.elim (covered hit)

theorem level_orbit_return_not_selected {E : V → V → Prop} {h r : V}
    {seeds : V → Prop} (different : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r) : ¬ LevelMaximalOrbitCone E h seeds r := by
  intro selected
  obtain ⟨s, seed, path⟩ := selected.1.2
  cases path with
  | refl => exact seedNotReturn r seed rfl
  | tail _ focus => exact return_vertex_not_focus different oldStrong focus

theorem level_orbit_return_relation_only_root {E : V → V → Prop} {S : V → Prop}
    (b : {v // S v}) (v : Option {v // S v}) (different : v ≠ some b) :
    ¬ returnRelation E S b none v := by
  cases v with
  | none => exact id
  | some v => intro same; exact different (congrArg some same)

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitAssemblyData vertices complete strong flat seedValid

theorem level_orbit_return_absorbed_focus_exit (x : LevelOrbitConeRoot E h seeds)
    {r : V} (member : DominatorCone E h x.val r) (returnEdge : E r h) :
    (data).focus x = none := by
  have focus := level_orbit_selected_focus_spec vertices complete strong flat seedValid x
  have same := focus.2.2.2 r h member (dominator_cone_excludes_root x.property.1.1) returnEdge
  rw [← same] at focus
  exact (level_orbit_selected_focus_none_iff vertices complete strong flat seedValid x).mpr
    focus

/-- Both return positions use the same actual quotient. A return free
emits no internal edges; an absorbed return disappears from the free
return flag. Neither case is a new assembly assumption. -/
theorem level_orbit_assembly_optional_return_spec (ret : Option V)
    (returnOnlyRoot : ∀ r, ret = some r → ∀ v, v ≠ h → ¬ E r v) :
    LevelAssemblySpec data (fun x => seeds x.val) (levelOrbitAssemblyFreeReturn E h seeds ret) :=
  level_orbit_assembly_spec vertices complete strong flat seedValid _ (fun f returned =>
    returnOnlyRoot f.val ((level_orbit_assembly_free_return_some_iff ret f).mp returned))

noncomputable def levelOrbitExtractedAssemblyWithReturn (ret : Option V)
    (returnOnlyRoot : ∀ r, ret = some r → ∀ v, v ≠ h → ¬ E r v) :
    LevelAssembly (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)
      (fun x => seeds x.val) (levelOrbitAssemblyFreeReturn E h seeds ret) :=
  ⟨data, level_orbit_assembly_optional_return_spec vertices complete strong flat seedValid
    ret returnOnlyRoot⟩

/-- In the manuscript's literal return augmentation the root-only
outgoing condition is derived from `returnRelation`, not assumed. -/
theorem level_return_augmented_orbit_assembly_spec {ambient : V → V → Prop}
    {block : V → Prop} (entry : {v // block v})
    (labels : List (Option {v // block v})) (allLabels : ∀ v, v ∈ labels)
    (roots : Option {v // block v} → Prop)
    (connected : Strong (returnRelation ambient block entry))
    (acyclic : Acyclic (deleteVertex (returnRelation ambient block entry) (some entry)))
    (valid : ∀ s, roots s → T1T2Collapse (returnRelation ambient block entry) s) :
    LevelAssemblySpec (levelOrbitAssemblyData labels allLabels connected acyclic valid)
      (fun x => roots x.val)
      (levelOrbitAssemblyFreeReturn (returnRelation ambient block entry) (some entry) roots
        (some none)) := by
  apply level_orbit_assembly_optional_return_spec labels allLabels connected acyclic valid
  intro r returned v nonroot
  have same : none = r := Option.some.inj returned
  subst r
  exact level_orbit_return_relation_only_root entry v nonroot

end ReducibleFlow.Formal


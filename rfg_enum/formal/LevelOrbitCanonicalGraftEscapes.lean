module
public import LevelOrbitGraftGraphIso

@[expose] public section

/-! Canonical free escape choices obey the original degree rule, also
with a physical return, by strongness of the original old graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid

theorem level_orbit_canonical_zero_nonreturn_no_shot
    (cones : FiniteListing (LevelOrbitConeRoot E h seeds))
    (frees : FiniteListing (LevelOrbitFreeLabel E h seeds)) (ret : Option V)
    (f : LevelOrbitFreeLabel E h seeds)
    (zero : levelNonReturnDegree cones frees (data).assembly (levelOrbitAssemblyFreeReturn E h seeds ret) f = 0)
    (b : V) (nonroot : b ≠ h) (surviving : ∀ r, ret = some r → b ≠ r) : ¬ E f.val b := by
  intro edge
  have representative := level_orbit_external_edge_target_representative f.property.2 edge nonroot
  cases image : levelOrbitAssemblyCollapse E h seeds b with
  | none => exact nonroot (level_orbit_assembly_collapse_none_iff.mp image)
  | some node =>
      rw [image] at representative
      have physical : LevelPhysicalNode (levelOrbitAssemblyFreeReturn E h seeds ret) node := by
        cases node with
        | inl x => exact True.intro
        | inr g =>
            intro selected
            have returned := (level_orbit_assembly_free_return_some_iff ret g).mp selected
            exact surviving g.val returned representative.symm
      have absent := (level_nonreturn_degree_zero cones frees (data).assembly
        (levelOrbitAssemblyFreeReturn E h seeds ret) f).mp zero node physical
      apply absent
      change E f.val (levelOrbitAssemblyRepresentative (some node))
      rw [representative]
      exact edge

theorem level_orbit_canonical_zero_degree_free_escape
    (cones : FiniteListing (LevelOrbitConeRoot E h seeds))
    (frees : FiniteListing (LevelOrbitFreeLabel E h seeds)) (f : LevelOrbitFreeLabel E h seeds)
    (zero : levelNonReturnDegree cones frees (data).assembly (levelOrbitAssemblyFreeReturn E h seeds none) f = 0) :
    E f.val h := by
  classical
  apply Classical.byContradiction
  intro noEscape
  have noExit : Sink E f.val := by
    intro b edge
    have nonroot : b ≠ h := fun same => noEscape (same ▸ edge)
    exact level_orbit_canonical_zero_nonreturn_no_shot vertices complete strong flat seedValid
      cones frees none f zero b nonroot (fun _ impossible => by cases impossible) edge
  exact f.property.1 (reach_from_sink_eq noExit (strong f.val h)).symm

theorem level_orbit_canonical_zero_physical_degree_free_escape
    (cones : FiniteListing (LevelOrbitConeRoot E h seeds))
    (frees : FiniteListing (LevelOrbitFreeLabel E h seeds)) (r : V) (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (returnOnlyRoot : ∀ v, v ≠ h → ¬ E r v) (f : LevelOrbitFreeLabel E h seeds)
    (zero : levelNonReturnDegree cones frees (data).assembly
      (levelOrbitAssemblyFreeReturn E h seeds (some r)) f = 0) : E f.val h := by
  classical
  by_cases returned : f.val = r
  · apply Classical.byContradiction
    intro noEscape
    have noExit : Sink E f.val := by
      intro b edge
      have nonroot : b ≠ h := fun same => noEscape (same ▸ edge)
      exact returnOnlyRoot b nonroot (returned ▸ edge)
    exact f.property.1 (reach_from_sink_eq noExit (strong f.val h)).symm
  · apply Classical.byContradiction
    intro noEscape
    let first : {v : V // v ≠ r} := ⟨f.val, returned⟩
    let last : {v : V // v ≠ r} := ⟨h, rootSurvives⟩
    have noExit : Sink (inducedRelation E (fun v => v ≠ r)) first := by
        intro b edge
        have nonroot : b.val ≠ h := fun same => noEscape (same ▸ edge)
        exact level_orbit_canonical_zero_nonreturn_no_shot vertices complete strong flat seedValid
          cones frees (some r) f zero b.val nonroot
          (fun s selected => (Option.some.inj selected).symm ▸ b.property) edge
    exact f.property.1 (congrArg Subtype.val (reach_from_sink_eq noExit (oldStrong first last))).symm

theorem level_orbit_canonical_graft_free_escape_rule
    (cones : FiniteListing (LevelOrbitConeRoot E h seeds))
    (frees : FiniteListing (LevelOrbitFreeLabel E h seeds)) (ret : Option V)
    (physical : ∀ r, ret = some r → h ≠ r ∧
      Strong (inducedRelation E (fun v => v ≠ r)) ∧ (∀ v, v ≠ h → ¬ E r v)) :
    LevelFreeEscapeRule cones frees (data).assembly (levelOrbitAssemblyFreeReturn E h seeds ret) (data).freeEscape := by
  intro f zero
  apply (level_orbit_canonical_graft_free_escape_iff vertices complete strong flat seedValid f).mpr
  cases ret with
  | none =>
      exact level_orbit_canonical_zero_degree_free_escape vertices complete strong flat seedValid
        cones frees f zero
  | some r =>
      have input := physical r rfl
      exact level_orbit_canonical_zero_physical_degree_free_escape vertices complete strong flat seedValid
        cones frees r input.1 input.2.1 input.2.2 f zero

end ReducibleFlow.Formal


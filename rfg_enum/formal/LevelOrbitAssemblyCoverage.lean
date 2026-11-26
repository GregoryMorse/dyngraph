module
public import LevelOrbitAssemblyEdgeTransport

@[expose] public section

/-! The direct-set coverage of the extracted assembly is derived from
actual entry paths and actual dominator cones, including single deletions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitAssemblyData vertices complete strong flat seedValid
local notation "collapse" => levelOrbitAssemblyCollapse E h seeds

theorem level_orbit_assembly_path_transport {v : V} (path : Reach E h v) :
    Reach (levelFedRelation data) none (collapse v) := by
  induction path with
  | refl =>
      rw [level_orbit_assembly_collapse_root]
      exact .refl
  | @tail a b before edge ih =>
      classical
      by_cases root : b = h
      · rw [root, level_orbit_assembly_collapse_root]
        exact .refl
      · rcases level_orbit_assembly_edge_transport vertices complete strong flat seedValid edge root
          with same | fed
        · exact same ▸ ih
        · exact .tail ih fed

theorem level_orbit_assembly_deleted_path_transport {S : V → Prop}
    {i : LevelOrbitAssemblyNode E h seeds} {v : V}
    (avoid : ∀ w, S w → collapse w ≠ i) (path : Reach (inside E S) h v) :
    Reach (deleteVertex (levelFedRelation data) i) none (collapse v) := by
  induction path with
  | refl =>
      rw [level_orbit_assembly_collapse_root]
      exact .refl
  | @tail a b before edge ih =>
      classical
      by_cases root : b = h
      · rw [root, level_orbit_assembly_collapse_root]
        exact .refl
      · rcases level_orbit_assembly_edge_transport vertices complete strong flat seedValid edge.2.2 root
          with same | fed
        · exact same ▸ ih
        · exact .tail ih ⟨avoid a edge.1, avoid b edge.2.1, fed⟩

theorem level_orbit_assembly_flow : Flow (levelFedRelation data) none := by
  intro node
  have path := level_orbit_assembly_path_transport vertices complete strong flat seedValid
    (strong h (levelOrbitAssemblyRepresentative node))
  simpa only [level_orbit_assembly_collapse_representative (strong h) node] using path

/-- Every quotient node other than a deleted cone node is reached while
avoiding that entire actual cone. The direct-set clause is not supplied
as a hypothesis or inferred from an arbitrary partition certificate. -/
theorem level_orbit_assembly_cone_avoid_coverage :
    ConeAvoidCoverage (levelFedRelation data) none LevelConeNode := by
  refine ⟨level_orbit_assembly_flow vertices complete strong flat seedValid, ?_⟩
  intro i cone target different
  cases i with
  | none => exact False.elim cone
  | some i =>
      cases i with
      | inr f => exact False.elim cone
      | inl x =>
          have outside : ¬ DominatorCone E h x.val (levelOrbitAssemblyRepresentative target) := by
            intro member
            have same := level_orbit_assembly_collapse_cone (strong h) x member
            exact different
              ((level_orbit_assembly_collapse_representative (strong h) target).symm.trans same)
          have path := entry_reaches_outside_whole_cone x.property.1.1 outside
          have avoid : ∀ w, ¬ DominatorCone E h x.val w → collapse w ≠ some (.inl x) := by
            intro w external same
            exact external ((level_orbit_assembly_collapse_cone_iff (strong h) x).mp same)
          have transported := level_orbit_assembly_deleted_path_transport
            vertices complete strong flat seedValid avoid path
          simpa only [level_orbit_assembly_collapse_representative (strong h) target]
            using transported

end ReducibleFlow.Formal


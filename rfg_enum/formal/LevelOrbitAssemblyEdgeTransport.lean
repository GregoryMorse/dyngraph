module
public import LevelOrbitAssemblyData

@[expose] public section

/-! Literal graph paths can be collapsed without introducing forbidden
assembly arcs. Internal cone arcs collapse to equal nodes. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Avoiding a cone root on an entry path avoids its whole cone. -/
theorem entry_reaches_outside_whole_cone {E : V → V → Prop} {h x v : V}
    (different : x ≠ h) (outside : ¬ DominatorCone E h x v) :
    Reach (inside E (fun w => ¬ DominatorCone E h x w)) h v := by
  have path := outside_cone_reachable outside
  clear outside
  induction path with
  | refl => exact .refl
  | @tail a b before edge ih =>
      exact .tail ih
        ⟨deleted_reachable_outside_cone different edge.1 before,
          deleted_reachable_outside_cone different edge.2.1 (.tail before edge), edge.2.2⟩

theorem level_orbit_external_edge_target_representative {E : V → V → Prop}
    {h a b : V} {seeds : V → Prop}
    (outside : ¬ LevelOrbitConeCovered E h seeds a) (edge : E a b) (nonroot : b ≠ h) :
    levelOrbitAssemblyRepresentative (levelOrbitAssemblyCollapse E h seeds b) = b := by
  have fiber := level_orbit_assembly_collapse_fiber E h seeds b
  cases image : levelOrbitAssemblyCollapse E h seeds b with
  | none => exact False.elim (nonroot (level_orbit_assembly_collapse_none_iff.mp image))
  | some node =>
      cases node with
      | inl x =>
          have member : DominatorCone E h x.val b := by
            simpa only [image, LevelOrbitAssemblyFiber] using fiber
          have sender : ¬ DominatorCone E h x.val a :=
            fun hit => outside ⟨x.val, x.property, hit⟩
          exact (cone_common_entry a b sender member edge).symm
      | inr f =>
          have same : b = f.val := by
            simpa only [image, LevelOrbitAssemblyFiber] using fiber
          exact same.symm

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitAssemblyData vertices complete strong flat seedValid
local notation "collapse" => levelOrbitAssemblyCollapse E h seeds

/-- Every actual arc with a non-entry target either stays inside one
selected cone or is an edge of the original fed assembly relation. -/
theorem level_orbit_assembly_edge_transport {a b : V} (edge : E a b) (nonroot : b ≠ h) :
    collapse a = collapse b ∨ levelFedRelation data (collapse a) (collapse b) := by
  have fiber := level_orbit_assembly_collapse_fiber E h seeds a
  cases source : collapse a with
  | none =>
      have same : a = h := level_orbit_assembly_collapse_none_iff.mp source
      subst a
      have outside : ¬ LevelOrbitConeCovered E h seeds h :=
        fun hit => level_orbit_covered_nonroot hit rfl
      have representative := level_orbit_external_edge_target_representative outside edge nonroot
      cases target : collapse b with
      | none => exact False.elim (nonroot (level_orbit_assembly_collapse_none_iff.mp target))
      | some node =>
          right
          change E h (levelOrbitAssemblyRepresentative (some node))
          rw [← target, representative]
          exact edge
  | some node =>
      cases node with
      | inl x =>
          have member : DominatorCone E h x.val a := by
            simpa only [source, LevelOrbitAssemblyFiber] using fiber
          classical
          by_cases stays : DominatorCone E h x.val b
          · exact Or.inl (level_orbit_assembly_collapse_cone (strong h) x stays).symm
          · have focus := level_orbit_selected_focus_spec vertices complete strong flat seedValid x
            have same := focus.2.2.2 a b member stays edge
            cases next : levelOrbitSelectedFocus vertices complete strong flat seedValid x with
            | none =>
                have root : b = h := by simpa only [next, levelOrbitFocusTarget] using same
                exact False.elim (nonroot root)
            | some y =>
                have root : b = y.val := by simpa only [next, levelOrbitFocusTarget] using same
                have target : collapse b = some (.inl y) := by
                  rw [root]
                  exact level_orbit_assembly_collapse_cone (strong h) y
                    (dominator_cone_self E h y.val)
                right
                rw [target]
                change levelOrbitSelectedFocus vertices complete strong flat seedValid x = some y
                exact next
      | inr f =>
          have same : a = f.val := by
            simpa only [source, LevelOrbitAssemblyFiber] using fiber
          have representative := level_orbit_external_edge_target_representative
            (same.symm ▸ f.property.2) edge nonroot
          cases target : collapse b with
          | none => exact False.elim (nonroot (level_orbit_assembly_collapse_none_iff.mp target))
          | some node =>
              right
              change E f.val (levelOrbitAssemblyRepresentative (some node))
              rw [← target, representative, ← same]
              exact edge

end ReducibleFlow.Formal


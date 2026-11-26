module
public import LevelOrbitConeFocusAssembly

@[expose] public section

/-! The actual quotient map onto marked-orbit cone roots and residual
free labels. The virtual root represents the original entry. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelOrbitFreeLabel (E : V → V → Prop) (h : V) (seeds : V → Prop) :=
  {v // LevelOrbitFree E h seeds v}

abbrev LevelOrbitAssemblyNode (E : V → V → Prop) (h : V) (seeds : V → Prop) :=
  Option (Sum (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds))

def levelOrbitAssemblyRepresentative {E : V → V → Prop} {h : V} {seeds : V → Prop} :
    LevelOrbitAssemblyNode E h seeds → V
  | none => h
  | some (.inl x) => x.val
  | some (.inr v) => v.val

def LevelOrbitAssemblyFiber {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (node : LevelOrbitAssemblyNode E h seeds) (v : V) : Prop :=
  match node with
  | none => v = h
  | some (.inl x) => DominatorCone E h x.val v
  | some (.inr f) => v = f.val

noncomputable def levelOrbitAssemblyCollapse (E : V → V → Prop) (h : V)
    (seeds : V → Prop) (v : V) : LevelOrbitAssemblyNode E h seeds := by
  classical
  exact if root : v = h then none else
    if covered : LevelOrbitConeCovered E h seeds v then
      some (.inl ⟨Classical.choose covered, (Classical.choose_spec covered).1⟩)
    else some (.inr ⟨v, root, covered⟩)

theorem level_orbit_assembly_collapse_fiber (E : V → V → Prop) (h : V)
    (seeds : V → Prop) (v : V) :
    LevelOrbitAssemblyFiber (levelOrbitAssemblyCollapse E h seeds v) v := by
  classical
  unfold levelOrbitAssemblyCollapse
  split
  · assumption
  · split
    · exact (Classical.choose_spec ‹LevelOrbitConeCovered E h seeds v›).2
    · rfl

theorem level_orbit_assembly_collapse_root (E : V → V → Prop) (h : V)
    (seeds : V → Prop) : levelOrbitAssemblyCollapse E h seeds h = none := by
  classical
  rw [levelOrbitAssemblyCollapse, dite_eq_left (rfl : h = h)]

theorem level_orbit_assembly_collapse_free {E : V → V → Prop} {h : V}
    {seeds : V → Prop} (v : LevelOrbitFreeLabel E h seeds) :
    levelOrbitAssemblyCollapse E h seeds v.val = some (.inr v) := by
  classical
  simp only [levelOrbitAssemblyCollapse, dite_eq_right v.property.1, dite_eq_right v.property.2]

theorem level_orbit_assembly_collapse_cone {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} (flow : Flow E h) (x : LevelOrbitConeRoot E h seeds)
    (member : DominatorCone E h x.val v) :
    levelOrbitAssemblyCollapse E h seeds v = some (.inl x) := by
  classical
  have covered : LevelOrbitConeCovered E h seeds v := ⟨x.val, x.property, member⟩
  rw [levelOrbitAssemblyCollapse, dite_eq_right (level_orbit_covered_nonroot covered),
    dite_eq_left covered]
  apply congrArg (fun y : LevelOrbitConeRoot E h seeds => some (Sum.inl y))
  apply Subtype.ext
  exact level_maximal_orbit_cones_disjoint flow (Classical.choose_spec covered).1
    x.property (Classical.choose_spec covered).2 member

theorem level_orbit_assembly_collapse_none_iff {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} : levelOrbitAssemblyCollapse E h seeds v = none ↔ v = h := by
  constructor
  · intro same
    have fiber := level_orbit_assembly_collapse_fiber E h seeds v
    simpa only [same, LevelOrbitAssemblyFiber] using fiber
  · intro same
    subst v
    exact level_orbit_assembly_collapse_root E h seeds

theorem level_orbit_assembly_collapse_cone_iff {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} (flow : Flow E h) (x : LevelOrbitConeRoot E h seeds) :
    levelOrbitAssemblyCollapse E h seeds v = some (.inl x) ↔ DominatorCone E h x.val v := by
  constructor
  · intro same
    have fiber := level_orbit_assembly_collapse_fiber E h seeds v
    simpa only [same, LevelOrbitAssemblyFiber] using fiber
  · exact level_orbit_assembly_collapse_cone flow x

theorem level_orbit_assembly_collapse_representative {E : V → V → Prop} {h : V}
    {seeds : V → Prop} (flow : Flow E h) (node : LevelOrbitAssemblyNode E h seeds) :
    levelOrbitAssemblyCollapse E h seeds (levelOrbitAssemblyRepresentative node) = node := by
  cases node with
  | none => exact level_orbit_assembly_collapse_root E h seeds
  | some node =>
      cases node with
      | inl x => exact level_orbit_assembly_collapse_cone flow x (dominator_cone_self E h x.val)
      | inr v => exact level_orbit_assembly_collapse_free v

end ReducibleFlow.Formal


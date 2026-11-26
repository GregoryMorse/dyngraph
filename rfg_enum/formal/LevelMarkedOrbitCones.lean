module
public import FocusStructure

@[expose] public section

/-! The cone roots selected by the actual focus-orbit closure of the
valid marks and child entries. Singleton cones are included. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LevelMarkedOrbit (E : V → V → Prop) (h : V) (seeds : V → Prop) (x : V) : Prop :=
  x ≠ h ∧ ∃ s, seeds s ∧ Reach (ConeFocus E h) s x

def LevelMaximalOrbitCone (E : V → V → Prop) (h : V) (seeds : V → Prop)
    (x : V) : Prop :=
  LevelMarkedOrbit E h seeds x ∧
    ∀ y, LevelMarkedOrbit E h seeds y → Dominates E h y x → y = x

def LevelOrbitConeCovered (E : V → V → Prop) (h : V) (seeds : V → Prop)
    (v : V) : Prop :=
  ∃ x, LevelMaximalOrbitCone E h seeds x ∧ DominatorCone E h x v

def LevelOrbitFree (E : V → V → Prop) (h : V) (seeds : V → Prop) (v : V) : Prop :=
  v ≠ h ∧ ¬ LevelOrbitConeCovered E h seeds v

theorem level_marked_orbit_seed {E : V → V → Prop} {h x : V} {seeds : V → Prop}
    (different : x ≠ h) (seed : seeds x) : LevelMarkedOrbit E h seeds x :=
  ⟨different, x, seed, .refl⟩

theorem level_marked_orbit_next {E : V → V → Prop} {h x y : V} {seeds : V → Prop}
    (orbit : LevelMarkedOrbit E h seeds x) (focus : ConeFocus E h x y)
    (different : y ≠ h) : LevelMarkedOrbit E h seeds y := by
  obtain ⟨_, s, seed, path⟩ := orbit
  exact ⟨different, s, seed, .tail path focus⟩

theorem focus_path_valid_forward {E : V → V → Prop} {h x y : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (path : Reach (ConeFocus E h) x y) (valid : T1T2Collapse E x) :
    T1T2Collapse E y := by
  induction path with
  | refl => exact valid
  | @tail a b _ focus ih =>
      obtain ⟨e, actual, atE⟩ :=
        valid_header_has_valid_focus vertices complete strong flat focus.1 ih
      exact cone_focus_unique actual focus ▸ atE

theorem level_marked_orbit_valid {E : V → V → Prop} {h x : V} {seeds : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (seedValid : ∀ s, seeds s → T1T2Collapse E s)
    (orbit : LevelMarkedOrbit E h seeds x) : T1T2Collapse E x := by
  obtain ⟨_, s, seed, path⟩ := orbit
  exact focus_path_valid_forward vertices complete strong flat path (seedValid s seed)

theorem level_maximal_orbit_cone_valid {E : V → V → Prop} {h x : V}
    {seeds : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (seedValid : ∀ s, seeds s → T1T2Collapse E s)
    (selected : LevelMaximalOrbitCone E h seeds x) : T1T2Collapse E x :=
  level_marked_orbit_valid vertices complete strong flat seedValid selected.1

/-- Select an outermost orbit cone containing an actual orbit vertex.
Finiteness and strict domination supply existence; no partition is assumed. -/
theorem level_orbit_maximal_ancestor {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (flow : Flow E h) (orbit : LevelMarkedOrbit E h seeds v) :
    ∃ x, LevelMaximalOrbitCone E h seeds x ∧ DominatorCone E h x v := by
  obtain ⟨x, member, source⟩ := finite_acyclic_source
    (S := fun x => LevelMarkedOrbit E h seeds x ∧ Dominates E h x v)
    vertices complete (strict_dominates_acyclic flow)
    ⟨v, orbit, dominates_self E h v⟩
  refine ⟨x, ⟨member.1, ?_⟩, member.2⟩
  intro y atY dominates
  classical
  by_cases same : y = x
  · exact same
  · exact False.elim (source y ⟨atY, dominates_trans dominates member.2⟩
      ⟨dominates, same⟩)

theorem level_maximal_orbit_cones_disjoint {E : V → V → Prop} {h x y v : V}
    {seeds : V → Prop} (flow : Flow E h)
    (first : LevelMaximalOrbitCone E h seeds x)
    (second : LevelMaximalOrbitCone E h seeds y)
    (left : DominatorCone E h x v) (right : DominatorCone E h y v) : x = y := by
  rcases dominators_chain (flow v) left right with before | after
  · exact second.2 x first.1 before
  · exact (first.2 y second.1 after).symm

theorem level_orbit_cone_unique_owner {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} (flow : Flow E h)
    (covered : LevelOrbitConeCovered E h seeds v) :
    ∃ x, LevelMaximalOrbitCone E h seeds x ∧ DominatorCone E h x v ∧
      ∀ y, LevelMaximalOrbitCone E h seeds y → DominatorCone E h y v → y = x := by
  obtain ⟨x, selected, member⟩ := covered
  exact ⟨x, selected, member, fun y atY inY =>
    level_maximal_orbit_cones_disjoint flow atY selected inY member⟩

theorem level_orbit_seed_covered {E : V → V → Prop} {h v : V} {seeds : V → Prop}
    (vertices : List V) (complete : ∀ w, w ∈ vertices) (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (seed : seeds v) :
    LevelOrbitConeCovered E h seeds v :=
  level_orbit_maximal_ancestor vertices complete flow
    (level_marked_orbit_seed (seedNonroot v seed) seed)

theorem level_orbit_covered_nonroot {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} (covered : LevelOrbitConeCovered E h seeds v) : v ≠ h := by
  obtain ⟨x, selected, member⟩ := covered
  intro same
  exact dominator_cone_excludes_root selected.1.1 (same ▸ member)

theorem level_orbit_free_has_no_seed {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (flow : Flow E h) (seedNonroot : ∀ s, seeds s → s ≠ h)
    (free : LevelOrbitFree E h seeds v) : ¬ seeds v :=
  fun seed => free.2 (level_orbit_seed_covered vertices complete flow seedNonroot seed)

theorem level_orbit_nonroot_partition {E : V → V → Prop} {h v : V}
    {seeds : V → Prop} : v ≠ h ↔
      LevelOrbitConeCovered E h seeds v ∨ LevelOrbitFree E h seeds v := by
  classical
  constructor
  · intro different
    by_cases covered : LevelOrbitConeCovered E h seeds v
    · exact Or.inl covered
    · exact Or.inr ⟨different, covered⟩
  · rintro (covered | free)
    · exact level_orbit_covered_nonroot covered
    · exact free.1

end ReducibleFlow.Formal


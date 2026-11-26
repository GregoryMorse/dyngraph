module
public import LevelOrbitConeLabelConservation

@[expose] public section

/-! The f-edges of the selected marked-orbit cones satisfy the original
assembly focus rules, directly from their graph escapes. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_maximal_orbit_focus_target {E : V → V → Prop} {h x e : V}
    {seeds : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E h) (selected : LevelMaximalOrbitCone E h seeds x)
    (focus : ConeFocus E h x e) (different : e ≠ h) :
    LevelMaximalOrbitCone E h seeds e := by
  obtain ⟨y, atY, member⟩ := level_orbit_maximal_ancestor vertices complete flow
    (level_marked_orbit_next selected.1 focus different)
  obtain ⟨a, inX, edge⟩ := focus.2.2.1
  have outside : ¬ DominatorCone E h y a := by
    intro inY
    have same := level_maximal_orbit_cones_disjoint flow selected atY inX inY
    subst y
    exact focus.2.1 member
  exact cone_common_entry a e outside member edge ▸ atY

theorem level_maximal_orbit_cone_has_focus {E : V → V → Prop} {h x : V}
    {seeds : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (seedValid : ∀ s, seeds s → T1T2Collapse E s)
    (selected : LevelMaximalOrbitCone E h seeds x) :
    ∃ e, ConeFocus E h x e ∧ (e = h ∨ LevelMaximalOrbitCone E h seeds e) := by
  obtain ⟨e, focus, _⟩ := valid_header_has_valid_focus vertices complete strong flat
    selected.1.1 (level_maximal_orbit_cone_valid vertices complete strong flat seedValid selected)
  refine ⟨e, focus, ?_⟩
  classical
  by_cases same : e = h
  · exact Or.inl same
  · exact Or.inr (level_maximal_orbit_focus_target vertices complete (strong h)
      selected focus same)

def LevelOrbitConeFocusArc {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (x y : LevelOrbitConeRoot E h seeds) : Prop := ConeFocus E h x.val y.val

theorem level_orbit_cone_focus_arcs_acyclic {E : V → V → Prop} {h : V}
    {seeds : V → Prop} (strong : Strong E) (flat : Acyclic (deleteVertex E h)) :
    Acyclic (LevelOrbitConeFocusArc (E := E) (h := h) (seeds := seeds)) := by
  intro x y edge back
  have deletedBack : Reach (deleteVertex E h) y.val x.val := by
    clear edge
    induction back with
    | refl => exact .refl
    | @tail a b _ focus ih =>
        exact reach_trans ih (flat_focus_strict_forward strong flat focus b.property.1.1).1
  exact (flat_focus_strict_forward strong flat edge y.property.1.1).2 deletedBack

/-- A predecessor whose focus is a selected root belongs to a different
selected cone. Flatness rules out its being inside the target's own cone. -/
theorem level_orbit_focus_predecessor_outside_target {E : V → V → Prop} {h p x : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (different : x ≠ h) (focus : ConeFocus E h p x) :
    ¬ DominatorCone E h x p := by
  intro member
  exact (flat_focus_strict_forward strong flat focus different).2
    (cone_reachable_avoiding_root different (strong h p) member)

/-- A selected cone whose root is neither a mark nor a child entry is
necessarily f-targeted by another selected cone; this is assembly clause
(iii), derived from the actual orbit predecessor. -/
theorem level_unseeded_orbit_cone_focus_targeted {E : V → V → Prop} {h x : V}
    {seeds : V → Prop} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (seedValid : ∀ s, seeds s → T1T2Collapse E s)
    (selected : LevelMaximalOrbitCone E h seeds x) (unseeded : ¬ seeds x) :
    ∃ y, LevelMaximalOrbitCone E h seeds y ∧ y ≠ x ∧ ConeFocus E h y x := by
  obtain ⟨s, seed, path⟩ := selected.1.2
  have predecessor : ∃ p, Reach (ConeFocus E h) s p ∧ ConeFocus E h p x := by
    cases path with
    | refl => exact False.elim (unseeded seed)
    | tail before focus => exact ⟨_, before, focus⟩
  obtain ⟨p, before, focus⟩ := predecessor
  obtain ⟨y, atY, inY⟩ := level_orbit_maximal_ancestor vertices complete (strong h)
    ⟨focus.1, s, seed, before⟩
  have different : y ≠ x := by
    intro same
    subst y
    exact level_orbit_focus_predecessor_outside_target strong flat selected.1.1 focus inY
  have outside : ¬ DominatorCone E h y x := by
    intro member
    exact different (selected.2 y atY.1 member)
  obtain ⟨e, outer, _⟩ := level_maximal_orbit_cone_has_focus vertices complete strong flat seedValid atY
  obtain ⟨a, inP, edge⟩ := focus.2.2.1
  have same : x = e := outer.2.2.2 a x (dominates_trans inY inP) outside edge
  exact ⟨y, atY, different, same.symm ▸ outer⟩

end ReducibleFlow.Formal


module
public import LevelOrbitAssemblyReturn

@[expose] public section

/-! A recursive cone content has the actual cone labels. Non-root
escapes return to its entry; the cone root's own escape is kept separate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelConeContentVertex (E : V → V → Prop) (h x : V) :=
  {v // DominatorCone E h x v}

def levelConeContentRoot (E : V → V → Prop) (h x : V) : LevelConeContentVertex E h x :=
  ⟨x, dominator_cone_self E h x⟩

def levelConeContentRelation (E : V → V → Prop) (h x e : V)
    (a b : LevelConeContentVertex E h x) : Prop :=
  (b.val ≠ x ∧ E a.val b.val) ∨ (b.val = x ∧ a.val ≠ x ∧ E a.val e)

noncomputable def levelConeContentProjection (E : V → V → Prop) (h x v : V) :
    LevelConeContentVertex E h x := by
  classical
  exact if member : DominatorCone E h x v then ⟨v, member⟩ else levelConeContentRoot E h x

theorem level_cone_content_projection_inside {E : V → V → Prop} {h x : V}
    (v : LevelConeContentVertex E h x) : levelConeContentProjection E h x v.val = v := by
  classical
  rw [levelConeContentProjection, dite_eq_left v.property]

theorem level_cone_content_projection_outside {E : V → V → Prop} {h x v : V}
    (outside : ¬ DominatorCone E h x v) :
    levelConeContentProjection E h x v = levelConeContentRoot E h x := by
  classical
  rw [levelConeContentProjection, dite_eq_right outside]

theorem level_cone_content_nonroot_edge_iff {E : V → V → Prop} {h x e : V}
    (a b : LevelConeContentVertex E h x) (nonroot : b.val ≠ x) :
    levelConeContentRelation E h x e a b ↔ E a.val b.val := by
  constructor
  · rintro (⟨_, edge⟩ | ⟨same, _⟩)
    · exact edge
    · exact False.elim (nonroot same)
  · intro edge
    exact Or.inl ⟨nonroot, edge⟩

theorem level_cone_content_root_edge_iff {E : V → V → Prop} {h x e : V}
    (a : LevelConeContentVertex E h x) :
    levelConeContentRelation E h x e a (levelConeContentRoot E h x) ↔ a.val ≠ x ∧ E a.val e := by
  simp only [levelConeContentRelation, levelConeContentRoot, ne_eq, not_true_eq_false,
    eq_self, false_and, true_and, false_or]

theorem level_cone_content_vertex_nonroot {E : V → V → Prop} {h x : V}
    (different : x ≠ h) (v : LevelConeContentVertex E h x) : v.val ≠ h := by
  intro same
  exact dominator_cone_excludes_root different (same ▸ v.property)

theorem level_cone_content_flat {E : V → V → Prop} {h x e : V}
    (different : x ≠ h) (flat : Acyclic (deleteVertex E h)) :
    Acyclic (deleteVertex (levelConeContentRelation E h x e) (levelConeContentRoot E h x)) := by
  have includeEdges : ∀ a b,
      deleteVertex (levelConeContentRelation E h x e) (levelConeContentRoot E h x) a b →
        deleteVertex E h a.val b.val := by
    intro a b edge
    have targetNe : b.val ≠ x := fun same => edge.2.1 (Subtype.ext same)
    exact ⟨level_cone_content_vertex_nonroot different a,
      level_cone_content_vertex_nonroot different b,
      (level_cone_content_nonroot_edge_iff a b targetNe).mp edge.2.2⟩
  intro a b edge back
  exact flat a.val b.val (includeEdges a b edge)
    (reach_map Subtype.val includeEdges back)

end ReducibleFlow.Formal


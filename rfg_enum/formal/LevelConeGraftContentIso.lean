module
public import LevelConeGraftCanonicalLabels
public import GraphIso

@[expose] public section

/-! Normalize a grafted actual cone and recover exactly its independent
recursive content graph, together with the separate root escape bit. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_escape_edge_iff (data : LevelConeGraftData C F B)
    (focus : Acyclic (levelFocusRelation data.assembly)) (c : C) (a : B c) :
    levelGraftRelation data (levelGraftConeVertex c a) (levelGraftFocusTarget data c) ↔
      LevelGraftEscapeSource data c a := by
  constructor
  · rintro (⟨target, _, _, same⟩ | ⟨source, _⟩)
    · apply False.elim
      apply level_graft_focus_outside_fiber data focus c
      rw [same]
      rfl
    · exact source
  · intro source
    exact Or.inr ⟨source, rfl⟩

theorem level_graft_root_escape_bit_iff (data : LevelConeGraftData C F B)
    (focus : Acyclic (levelFocusRelation data.assembly)) (c : C) :
    levelGraftRelation data (levelGraftConeVertex c (data.root c)) (levelGraftFocusTarget data c) ↔
      data.ownEscape c = true := by
  rw [level_graft_escape_edge_iff data focus c]
  simp only [LevelGraftEscapeSource, eq_self, ne_eq, not_true_eq_false,
    true_and, false_and, or_false]

noncomputable def levelGraftNormalizedContentIso (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret) (c : C) :
    GraphIso (data.content c)
      (levelConeContentRelation (levelGraftRelation data) none
        (levelGraftConeVertex c (data.root c)) (levelGraftFocusTarget data c)) := by
  let labels := levelGraftContentLabels data contents marks ret assembly c
  refine ⟨labels.forward, labels.backward, labels.left_inverse, labels.right_inverse, ?_⟩
  intro a b
  change data.content c a b ↔
    (levelGraftConeVertex c b ≠ levelGraftConeVertex c (data.root c) ∧
      levelGraftRelation data (levelGraftConeVertex c a) (levelGraftConeVertex c b)) ∨
    (levelGraftConeVertex c b = levelGraftConeVertex c (data.root c) ∧
      levelGraftConeVertex c a ≠ levelGraftConeVertex c (data.root c) ∧
      levelGraftRelation data (levelGraftConeVertex c a) (levelGraftFocusTarget data c))
  classical
  by_cases root : b = data.root c
  · subst b
    constructor
    · intro edge
      have nonroot : a ≠ data.root c := by
        intro same
        subst a
        exact (contents c).2.2.1 _ edge
      exact Or.inr ⟨rfl, fun same => nonroot (level_graft_cone_vertex_injective c _ _ same),
        (level_graft_escape_edge_iff data assembly.1 c a).mpr (Or.inr ⟨nonroot, edge⟩)⟩
    · rintro (⟨impossible, _⟩ | ⟨_, nonroot, escape⟩)
      · exact False.elim (impossible rfl)
      · rcases (level_graft_escape_edge_iff data assembly.1 c a).mp escape with own | inner
        · apply False.elim
          apply nonroot
          rw [own.1]
        · exact inner.2
  · have different : (levelGraftConeVertex c b : LevelConeGraftVertex C F B) ≠
        levelGraftConeVertex c (data.root c) :=
      fun same => root (level_graft_cone_vertex_injective c _ _ same)
    constructor
    · intro edge
      exact Or.inl ⟨different, (level_graft_internal_edge_iff data assembly.1 c a b).mpr ⟨root, edge⟩⟩
    · rintro (⟨_, internal⟩ | ⟨same, _⟩)
      · exact ((level_graft_internal_edge_iff data assembly.1 c a b).mp internal).2
      · exact False.elim (different same)

end ReducibleFlow.Formal


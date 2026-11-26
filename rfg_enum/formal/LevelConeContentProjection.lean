module
public import LevelConeContent

@[expose] public section

/-! Literal projection onto a normalized cone, with all exterior labels
sent to its entry. This supplies strongness, not a strong-fiber premise. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_projection_edge {E : V → V → Prop} {h x e a b : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h))
    (focus : ConeFocus E h x e) (edge : E a b) :
    levelConeContentProjection E h x a = levelConeContentProjection E h x b ∨
      levelConeContentRelation E h x e (levelConeContentProjection E h x a)
        (levelConeContentProjection E h x b) := by
  classical
  by_cases inA : DominatorCone E h x a <;> by_cases inB : DominatorCone E h x b
  · have nonroot : b ≠ x := by
      intro same
      subst b
      exact flat_cone_no_shot_root strong flat focus.1 inA edge
    right
    rw [level_cone_content_projection_inside ⟨a, inA⟩,
      level_cone_content_projection_inside ⟨b, inB⟩]
    exact Or.inl ⟨nonroot, edge⟩
  · have escape : E a e := focus.2.2.2 a b inA inB edge ▸ edge
    by_cases root : a = x
    · left
      subst a
      rw [level_cone_content_projection_inside ⟨x, dominator_cone_self E h x⟩,
        level_cone_content_projection_outside inB]
      rfl
    · right
      rw [level_cone_content_projection_inside ⟨a, inA⟩,
        level_cone_content_projection_outside inB]
      exact Or.inr ⟨rfl, root, escape⟩
  · left
    have root := cone_common_entry a b inA inB edge
    subst b
    rw [level_cone_content_projection_outside inA,
      level_cone_content_projection_inside ⟨x, dominator_cone_self E h x⟩]
    rfl
  · left
    rw [level_cone_content_projection_outside inA, level_cone_content_projection_outside inB]

theorem level_cone_content_strong {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e) :
    Strong (levelConeContentRelation E h x e) := by
  intro a b
  have path := reach_map_skipping (levelConeContentProjection E h x)
    (fun _ _ edge => level_cone_content_projection_edge strong flat focus edge)
    (strong a.val b.val)
  simpa only [level_cone_content_projection_inside] using path

theorem level_cone_content_loopless {E : V → V → Prop} {h x e : V}
    (different : x ≠ h) (flat : Acyclic (deleteVertex E h)) :
    ∀ a, ¬ levelConeContentRelation E h x e a a := by
  intro a edge
  rcases edge with original | escape
  · exact flat a.val a.val
      ⟨level_cone_content_vertex_nonroot different a,
        level_cone_content_vertex_nonroot different a, original.2⟩ .refl
  · exact escape.2.1 escape.1

noncomputable def levelConeContentListing (listing : FiniteListing V)
    (E : V → V → Prop) (h x : V) : FiniteListing (LevelConeContentVertex E h x) :=
  subtypeListing listing _

theorem level_cone_content_root_valid (listing : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e) :
    T1T2Collapse (levelConeContentRelation E h x e) (levelConeContentRoot E h x) :=
  flat_root_reducible (levelConeContentListing listing E h x).elements
    (levelConeContentListing listing E h x).complete
    (level_cone_content_strong strong flat focus (levelConeContentRoot E h x))
    (level_cone_content_flat focus.1 flat)

end ReducibleFlow.Formal


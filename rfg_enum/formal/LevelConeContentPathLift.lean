module
public import LevelConeContentProjection

@[expose] public section

/-! Lift normalized cone paths through the actual exterior detour.
Deleted paths avoid the original deleted label, even for exterior labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_external_entry_path {E : V → V → Prop} {h x a : V}
    (strong : Strong E) (outside : ¬ DominatorCone E h x a)
    {C : LevelConeContentVertex E h x → Prop} (rootIn : C (levelConeContentRoot E h x)) :
    Reach (inside E (fun v => C (levelConeContentProjection E h x v))) a x := by
  obtain ⟨xs, path, clean⟩ := exit_return_segment cone_common_entry outside (strong a x)
  have rootImage : levelConeContentProjection E h x x = levelConeContentRoot E h x :=
    level_cone_content_projection_inside (levelConeContentRoot E h x)
  have cover : ∀ v, v ∈ xs ++ [x] → C (levelConeContentProjection E h x v) := by
    intro v member
    rcases (show v ∈ xs ∨ v = x by simpa using member) with old | same
    · rw [level_cone_content_projection_outside (clean v old)]
      exact rootIn
    · subst v
      rw [rootImage]
      exact rootIn
  exact walk_to_reach (walk_inside_of_vertices (path_to_walk path) cover)

theorem level_cone_content_edge_lift_inside {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (focus : ConeFocus E h x e)
    {C : LevelConeContentVertex E h x → Prop} {a b : LevelConeContentVertex E h x}
    (edge : inside (levelConeContentRelation E h x e) C a b) :
    Reach (inside E (fun v => C (levelConeContentProjection E h x v))) a.val b.val := by
  have source : C (levelConeContentProjection E h x a.val) := by
    rw [level_cone_content_projection_inside]
    exact edge.1
  rcases edge.2.2 with forward | escape
  · have target : C (levelConeContentProjection E h x b.val) := by
      rw [level_cone_content_projection_inside]
      exact edge.2.1
    exact reach_edge ⟨source, target, forward.2⟩
  · have same : b = levelConeContentRoot E h x := Subtype.ext escape.1
    have rootIn : C (levelConeContentRoot E h x) := same ▸ edge.2.1
    have target : C (levelConeContentProjection E h x e) := by
      rw [level_cone_content_projection_outside focus.2.1]
      exact rootIn
    rw [escape.1]
    exact reach_trans (reach_edge ⟨source, target, escape.2.2⟩)
      (level_cone_content_external_entry_path strong focus.2.1 rootIn)

theorem level_cone_content_reach_lift_inside {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (focus : ConeFocus E h x e)
    {C : LevelConeContentVertex E h x → Prop} {a b : LevelConeContentVertex E h x}
    (path : Reach (inside (levelConeContentRelation E h x e) C) a b) :
    Reach (inside E (fun v => C (levelConeContentProjection E h x v))) a.val b.val := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact reach_trans ih (level_cone_content_edge_lift_inside strong focus edge)

theorem level_cone_content_deleted_reach_lift {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (focus : ConeFocus E h x e) (d : V)
    {a b : LevelConeContentVertex E h x}
    (path : Reach (deleteVertex (levelConeContentRelation E h x e)
      (levelConeContentProjection E h x d)) a b) : Reach (deleteVertex E d) a.val b.val := by
  have restricted : Reach (inside (levelConeContentRelation E h x e)
      (fun v => v ≠ levelConeContentProjection E h x d)) a b :=
    reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2⟩) path
  have lifted := level_cone_content_reach_lift_inside strong focus restricted
  exact reach_mono (fun _ _ edge =>
    ⟨fun same => edge.1 (congrArg (levelConeContentProjection E h x) same),
      fun same => edge.2.1 (congrArg (levelConeContentProjection E h x) same), edge.2.2⟩) lifted

theorem level_cone_content_dominates_pushforward {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (focus : ConeFocus E h x e)
    (a b : LevelConeContentVertex E h x) {d : V} (dom : Dominates E a.val d b.val) :
    Dominates (levelConeContentRelation E h x e) a (levelConeContentProjection E h x d) b := by
  rcases dom with atRoot | atTarget | noPath
  · have same : levelConeContentProjection E h x d = a := by
      rw [atRoot, level_cone_content_projection_inside]
    exact Or.inl same
  · have same : levelConeContentProjection E h x d = b := by
      rw [atTarget, level_cone_content_projection_inside]
    exact Or.inr (Or.inl same)
  · exact Or.inr (Or.inr (fun path =>
      noPath (level_cone_content_deleted_reach_lift strong focus d path)))

end ReducibleFlow.Formal


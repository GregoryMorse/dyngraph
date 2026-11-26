module
public import LevelConeContentReturn

@[expose] public section

/-! Normalize and restore the actual outgoing edges of a cone. The root
escape bit is independent data because normalization removes its loop. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def levelConeContentReconstruct {E : V → V → Prop} {h x : V} (e : V)
    (content : LevelConeContentVertex E h x → LevelConeContentVertex E h x → Prop)
    (ownEscape : Prop) (a : LevelConeContentVertex E h x) (b : V) : Prop :=
  (∃ target : LevelConeContentVertex E h x,
    target.val = b ∧ target.val ≠ x ∧ content a target) ∨
  (b = e ∧ ((a.val = x ∧ ownEscape) ∨
    (a.val ≠ x ∧ content a (levelConeContentRoot E h x))))

theorem level_cone_content_restore_outgoing {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (a : LevelConeContentVertex E h x) (b : V) :
    levelConeContentReconstruct e (levelConeContentRelation E h x e) (E x e) a b ↔ E a.val b := by
  constructor
  · rintro (⟨target, same, nonroot, internal⟩ | ⟨target, root | nonroot⟩)
    · exact same ▸ (level_cone_content_nonroot_edge_iff a target nonroot).mp internal
    · rw [root.1, target]
      exact root.2
    · rw [target]
      exact ((level_cone_content_root_edge_iff a).mp nonroot.2).2
  · intro edge
    classical
    by_cases member : DominatorCone E h x b
    · have nonroot : b ≠ x := by
        intro same
        subst b
        exact flat_cone_no_shot_root strong flat focus.1 a.property edge
      exact Or.inl ⟨⟨b, member⟩, rfl, nonroot,
        (level_cone_content_nonroot_edge_iff a ⟨b, member⟩ nonroot).mpr edge⟩
    · have target : b = e := focus.2.2.2 a.val b a.property member edge
      refine Or.inr ⟨target, ?_⟩
      have escape : E a.val e := target ▸ edge
      by_cases root : a.val = x
      · exact Or.inl ⟨root, root ▸ escape⟩
      · exact Or.inr ⟨root, (level_cone_content_root_edge_iff a).mpr ⟨root, escape⟩⟩

theorem level_cone_content_zero_degree_root_escape {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (zero : ∀ b, ¬ levelConeContentRelation E h x e (levelConeContentRoot E h x) b) : E x e := by
  classical
  apply Classical.byContradiction
  intro noEscape
  have noOutgoing : ∀ b, ¬ E x b := by
    intro b edge
    by_cases member : DominatorCone E h x b
    · have different : b ≠ x := by
        intro same
        subst b
        exact flat_cone_no_shot_root strong flat focus.1 (dominator_cone_self E h x) edge
      exact zero ⟨b, member⟩ (Or.inl ⟨different, edge⟩)
    · exact noEscape (focus.2.2.2 x b (dominator_cone_self E h x) member edge ▸ edge)
  obtain ⟨xs, path⟩ := reach_has_path (strong x h)
  cases path with
  | nil => exact focus.1 rfl
  | cons edge _ _ => exact noOutgoing _ edge

/-- The same forced-bit rule uses the non-return degree when a physical
return is present. Strongness of the old graph supplies the necessary
escape independently of the edge into that return. -/
theorem level_cone_content_zero_nonreturn_degree_root_escape {E : V → V → Prop} {h x e r : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (entrySurvives : x ≠ r) (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (zero : ∀ b : LevelConeContentVertex E h x, b.val ≠ r →
      ¬ levelConeContentRelation E h x e (levelConeContentRoot E h x) b) : E x e := by
  classical
  apply Classical.byContradiction
  intro noEscape
  have noOutgoing : ∀ b, b ≠ r → ¬ E x b := by
    intro b retained edge
    by_cases member : DominatorCone E h x b
    · have different : b ≠ x := by
        intro same
        subst b
        exact flat_cone_no_shot_root strong flat focus.1 (dominator_cone_self E h x) edge
      exact zero ⟨b, member⟩ retained (Or.inl ⟨different, edge⟩)
    · exact noEscape (focus.2.2.2 x b (dominator_cone_self E h x) member edge ▸ edge)
  obtain ⟨xs, path⟩ := reach_has_path
    (oldStrong (⟨x, entrySurvives⟩ : {v : V // v ≠ r}) ⟨h, rootSurvives⟩)
  cases path with
  | nil => exact focus.1 rfl
  | @cons _ b _ _ edge _ _ => exact noOutgoing b.val b.property edge

end ReducibleFlow.Formal


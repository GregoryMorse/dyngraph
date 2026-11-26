module
public import LevelConeContentPathLift

@[expose] public section

/-! Reverse domination transport from normalized contents. Deleting the
actual focus confines an internal path and deletes the normalized entry. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_projection_nonroot_preimage {E : V → V → Prop} {h x v : V}
    (d : LevelConeContentVertex E h x) (nonroot : d.val ≠ x)
    (image : levelConeContentProjection E h x v = d) : v = d.val := by
  classical
  by_cases member : DominatorCone E h x v
  · rw [level_cone_content_projection_inside ⟨v, member⟩] at image
    exact congrArg Subtype.val image
  · rw [level_cone_content_projection_outside member] at image
    exact False.elim (nonroot (congrArg Subtype.val image).symm)

theorem level_cone_content_focus_deleted_projection {E : V → V → Prop} {h x e w : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (r : LevelConeContentVertex E h x) (nonroot : r.val ≠ x)
    (path : Reach (deleteVertex E e) r.val w) :
    DominatorCone E h x w ∧ w ≠ x ∧
      Reach (deleteVertex (levelConeContentRelation E h x e) (levelConeContentRoot E h x))
        r (levelConeContentProjection E h x w) := by
  induction path with
  | refl =>
      refine ⟨r.property, nonroot, ?_⟩
      rw [level_cone_content_projection_inside]
      exact .refl
  | @tail a b _ edge ih =>
      have member : DominatorCone E h x b := by
        apply Classical.byContradiction
        intro outside
        exact edge.2.1 (focus.2.2.2 a b ih.1 outside edge.2.2)
      have different : b ≠ x := by
        intro same
        subst b
        exact flat_cone_no_shot_root strong flat focus.1 ih.1 edge.2.2
      refine ⟨member, different, .tail ih.2.2 ?_⟩
      rw [level_cone_content_projection_inside ⟨a, ih.1⟩,
        level_cone_content_projection_inside ⟨b, member⟩]
      exact ⟨fun same => ih.2.1 (congrArg Subtype.val same),
        fun same => different (congrArg Subtype.val same), Or.inl ⟨different, edge.2.2⟩⟩

theorem level_cone_content_nonroot_dominates_lift {E : V → V → Prop} {h x e w : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (r d : LevelConeContentVertex E h x) (nonroot : d.val ≠ x)
    (dom : Dominates (levelConeContentRelation E h x e) r d
      (levelConeContentProjection E h x w)) : Dominates E r.val d.val w := by
  rcases dom with same | same | absent
  · exact Or.inl (congrArg Subtype.val same)
  · exact Or.inr (Or.inl
      (level_cone_content_projection_nonroot_preimage d nonroot same.symm).symm)
  · right
    right
    intro path
    have mapped := reach_map_skipping (levelConeContentProjection E h x)
      (F := deleteVertex (levelConeContentRelation E h x e) d)
      (fun a b (edge : deleteVertex E d.val a b) => by
        rcases level_cone_content_projection_edge strong flat focus edge.2.2 with equal | next
        · exact Or.inl equal
        · exact Or.inr ⟨fun same => edge.1
            (level_cone_content_projection_nonroot_preimage d nonroot same),
            fun same => edge.2.1
            (level_cone_content_projection_nonroot_preimage d nonroot same), next⟩) path
    rw [level_cone_content_projection_inside] at mapped
    exact absent mapped

theorem level_cone_content_root_dominates_focus_lift {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (r w : LevelConeContentVertex E h x) (nonroot : r.val ≠ x)
    (dom : Dominates (levelConeContentRelation E h x e) r (levelConeContentRoot E h x) w) :
    Dominates E r.val e w.val := by
  right
  right
  intro path
  obtain ⟨_, targetNe, mapped⟩ :=
    level_cone_content_focus_deleted_projection strong flat focus r nonroot path
  rw [level_cone_content_projection_inside] at mapped
  rcases dom with same | same | absent
  · exact nonroot (congrArg Subtype.val same).symm
  · exact targetNe (congrArg Subtype.val same).symm
  · exact absent mapped

end ReducibleFlow.Formal


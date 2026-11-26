module
public import LevelConeContentPathLift

@[expose] public section

/-! The inverse image of each normalized cone cycle is an actual strong
set. Exterior labels can be used in this set without assuming that their
collapsed fiber is itself strong. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_outside_deleted_path {E : V → V → Prop} {h x a b : V}
    (outside : ¬ DominatorCone E h x a) (path : Reach (deleteVertex E x) a b) :
    ¬ DominatorCone E h x b ∧
      Reach (inside E (fun v => ¬ DominatorCone E h x v)) a b := by
  induction path with
  | refl => exact ⟨outside, .refl⟩
  | @tail p q _ edge ih =>
      have target : ¬ DominatorCone E h x q :=
        fun member => edge.2.1 (cone_common_entry p q ih.1 member edge.2.2)
      exact ⟨target, .tail ih.2 ⟨ih.1, target, edge.2.2⟩⟩

theorem level_cone_content_outside_path_in_preimage {E : V → V → Prop} {h x a b : V}
    {C : LevelConeContentVertex E h x → Prop} (rootIn : C (levelConeContentRoot E h x))
    (path : Reach (inside E (fun v => ¬ DominatorCone E h x v)) a b) :
    Reach (inside E (fun v => C (levelConeContentProjection E h x v))) a b := by
  apply reach_mono (h := path)
  intro p q edge
  refine ⟨?_, ?_, edge.2.2⟩
  · change C (levelConeContentProjection E h x p)
    rw [level_cone_content_projection_outside edge.1]
    exact rootIn
  · change C (levelConeContentProjection E h x q)
    rw [level_cone_content_projection_outside edge.2.1]
    exact rootIn

theorem level_cone_content_region_preimage_strong {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    {C : LevelConeContentVertex E h x → Prop} (rootIn : C (levelConeContentRoot E h x))
    (regionStrong : ∀ a b, C a → C b →
      Reach (inside (levelConeContentRelation E h x e) C) a b)
    (incoming : ∃ a, C a ∧ levelConeContentRelation E h x e a (levelConeContentRoot E h x)) :
    ∀ a b, C (levelConeContentProjection E h x a) → C (levelConeContentProjection E h x b) →
      Reach (inside E (fun v => C (levelConeContentProjection E h x v))) a b := by
  let S := fun v => C (levelConeContentProjection E h x v)
  obtain ⟨sender, senderIn, exit⟩ := incoming
  have escaped : E sender.val e := (level_cone_content_root_edge_iff sender).mp exit |>.2
  have toSender : Reach (inside E S) x sender.val :=
    level_cone_content_reach_lift_inside strong focus
      (regionStrong (levelConeContentRoot E h x) sender rootIn senderIn)
  have atSender : S sender.val := by
    dsimp only [S]
    rw [level_cone_content_projection_inside]
    exact senderIn
  have atEscape : S e := by
    dsimp only [S]
    rw [level_cone_content_projection_outside focus.2.1]
    exact rootIn
  have escapeToRoot : Reach (inside E S) e h :=
    level_cone_content_outside_path_in_preimage rootIn
      (level_cone_content_outside_deleted_path focus.2.1
        (cone_focus_root_scc strong flat focus).2.2).2
  have toOldRoot : Reach (inside E S) x h :=
    reach_trans (.tail toSender ⟨atSender, atEscape, escaped⟩) escapeToRoot
  have toEntry : ∀ v, S v → Reach (inside E S) v x := by
    intro v member
    classical
    by_cases inCone : DominatorCone E h x v
    · have inC : C (⟨v, inCone⟩ : LevelConeContentVertex E h x) := by
        change C (levelConeContentProjection E h x v) at member
        rw [level_cone_content_projection_inside ⟨v, inCone⟩] at member
        exact member
      exact level_cone_content_reach_lift_inside strong focus
        (regionStrong ⟨v, inCone⟩ (levelConeContentRoot E h x) inC rootIn)
    · exact level_cone_content_external_entry_path strong inCone rootIn
  have fromEntry : ∀ v, S v → Reach (inside E S) x v := by
    intro v member
    classical
    by_cases inCone : DominatorCone E h x v
    · have inC : C (⟨v, inCone⟩ : LevelConeContentVertex E h x) := by
        change C (levelConeContentProjection E h x v) at member
        rw [level_cone_content_projection_inside ⟨v, inCone⟩] at member
        exact member
      exact level_cone_content_reach_lift_inside strong focus
        (regionStrong (levelConeContentRoot E h x) ⟨v, inCone⟩ rootIn inC)
    · exact reach_trans toOldRoot (level_cone_content_outside_path_in_preimage rootIn
        (entry_reaches_outside_whole_cone focus.1 inCone))
  intro a b atA atB
  exact reach_trans (toEntry a atA) (fromEntry b atB)

theorem level_cone_content_cycle_preimage_strong {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    {a : LevelConeContentVertex E h x} {xs : List (LevelConeContentVertex E h x)}
    (cycle : SimpleCycle (levelConeContentRelation E h x e) a xs) :
    ∀ p q, levelConeContentProjection E h x p ∈ xs → levelConeContentProjection E h x q ∈ xs →
      Reach (inside E (fun v => levelConeContentProjection E h x v ∈ xs)) p q := by
  have rootIn := flat_cycle_contains_root (level_cone_content_flat focus.1 flat) cycle
  obtain ⟨sender, member, edge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty rootIn
  exact level_cone_content_region_preimage_strong strong flat focus rootIn
    (cycle_vertices_strong cycle) ⟨sender, member, edge⟩

end ReducibleFlow.Formal


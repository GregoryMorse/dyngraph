module
public import LevelConeGraftStrongness

@[expose] public section

/-! Restricted assembly paths lift while avoiding whole cone fibers,
including the interior part of every lifted cone escape. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_cone_escape_restricted (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (c : C) (a : B c)
    {P : Option (Sum C F) → Prop} (sourceIn : P (some (.inl c)))
    (targetIn : P ((data.assembly.focus c).map Sum.inl)) :
    Reach (inside (levelGraftRelation data) (fun v => P (levelGraftProjection v)))
      (levelGraftConeVertex c a) (levelGraftFocusTarget data c) := by
  have atTarget : P (levelGraftProjection (levelGraftFocusTarget data c)) := by
    rw [level_graft_projection_focus]
    exact targetIn
  have nonrootPath : ∀ v : B c, v ≠ data.root c →
      Reach (inside (levelGraftRelation data) (fun v => P (levelGraftProjection v)))
        (levelGraftConeVertex c v) (levelGraftFocusTarget data c) := by
    intro v different
    obtain ⟨xs, path⟩ := reach_has_path ((contents c).1 v (data.root c))
    obtain ⟨sender, escape, senderNe, before⟩ := path_last_avoiding path different
    have toSender := reach_map (levelGraftConeVertex (F := F) c)
      (fun _ b edge => show inside (levelGraftRelation data)
        (fun v => P (levelGraftProjection v)) _ _ from
        ⟨sourceIn, sourceIn, Or.inl ⟨b, edge.2.1, edge.2.2, rfl⟩⟩) before
    exact .tail toSender ⟨sourceIn, atTarget, Or.inr ⟨Or.inr ⟨senderNe, escape⟩, rfl⟩⟩
  classical
  by_cases root : a = data.root c
  · subst a
    by_cases own : data.ownEscape c = true
    · exact reach_edge ⟨sourceIn, atTarget, Or.inr ⟨Or.inl ⟨rfl, own⟩, rfl⟩⟩
    · have outgoing : ∃ b, data.content c (data.root c) b := by
        by_cases existsEdge : ∃ b, data.content c (data.root c) b
        · exact existsEdge
        · exact False.elim (own ((contents c).2.2.2 (fun b edge => existsEdge ⟨b, edge⟩)))
      obtain ⟨b, edge⟩ := outgoing
      have different : b ≠ data.root c := by
        intro same
        subst b
        exact (contents c).2.2.1 _ edge
      have first : Reach (inside (levelGraftRelation data) (fun v => P (levelGraftProjection v)))
          (levelGraftConeVertex c (data.root c)) (levelGraftConeVertex c b) :=
        reach_edge ⟨sourceIn, sourceIn, Or.inl ⟨b, different, edge, rfl⟩⟩
      exact reach_trans first (nonrootPath b different)
  · exact nonrootPath a root

theorem level_graft_fed_edge_lift_restricted (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) {P : Option (Sum C F) → Prop}
    {a b : Option (Sum C F)} (edge : inside (levelFedRelation data.assembly) P a b) :
    Reach (inside (levelGraftRelation data) (fun v => P (levelGraftProjection v)))
      (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  have atA : P (levelGraftProjection (levelGraftRepresentative data a)) := by
    rw [level_graft_projection_representative]
    exact edge.1
  have atB : P (levelGraftProjection (levelGraftRepresentative data b)) := by
    rw [level_graft_projection_representative]
    exact edge.2.1
  cases b with
  | none => cases a <;> exact False.elim edge.2.2
  | some b =>
      cases a with
      | none => exact reach_edge ⟨atA, atB, b, edge.2.2, rfl⟩
      | some a =>
          cases a with
          | inr f => exact reach_edge ⟨atA, atB, Or.inl ⟨b, edge.2.2, rfl⟩⟩
          | inl c =>
              cases b with
              | inr f => exact False.elim edge.2.2
              | inl d =>
                  have targetIn : P ((data.assembly.focus c).map Sum.inl) := by
                    rw [edge.2.2]
                    exact edge.2.1
                  have path := level_graft_cone_escape_restricted data contents c (data.root c)
                    edge.1 targetIn
                  have same : levelGraftFocusTarget data c = levelGraftRepresentative data (some (.inl d)) := by
                    change levelGraftRepresentative data ((data.assembly.focus c).map Sum.inl) = _
                    rw [edge.2.2]
                    rfl
                  exact same ▸ path

theorem level_graft_fed_path_lift_restricted (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) {P : Option (Sum C F) → Prop}
    {a b : Option (Sum C F)} (path : Reach (inside (levelFedRelation data.assembly) P) a b) :
    Reach (inside (levelGraftRelation data) (fun v => P (levelGraftProjection v)))
      (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact reach_trans ih (level_graft_fed_edge_lift_restricted data contents edge)

end ReducibleFlow.Formal


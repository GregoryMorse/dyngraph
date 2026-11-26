module
public import LevelConeGraftFlatness

@[expose] public section

/-! Construct entry and escape paths in each independent recursive
content fiber, then lift the original assembly's fed paths. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_cone_flow (data : LevelConeGraftData C F B) (c : C)
    (strong : Strong (data.content c)) (a : B c) :
    Reach (inside (levelGraftRelation data) (LevelGraftFiber c))
      (levelGraftConeVertex c (data.root c)) (levelGraftConeVertex c a) := by
  have path := (reach_root_eraseIncoming_iff).mpr (strong (data.root c) a)
  exact reach_map (levelGraftConeVertex c)
    (fun _ b edge => ⟨rfl, rfl, Or.inl ⟨b, edge.1, edge.2, rfl⟩⟩) path

theorem level_graft_nonroot_cone_escape (data : LevelConeGraftData C F B) (c : C)
    (strong : Strong (data.content c)) (a : B c) (nonroot : a ≠ data.root c) :
    Reach (levelGraftRelation data) (levelGraftConeVertex c a) (levelGraftFocusTarget data c) := by
  obtain ⟨xs, path⟩ := reach_has_path (strong a (data.root c))
  obtain ⟨sender, escape, senderNe, before⟩ := path_last_avoiding path nonroot
  have toSender : Reach (levelGraftRelation data) (levelGraftConeVertex c a)
      (levelGraftConeVertex c sender) :=
    reach_map (levelGraftConeVertex c)
      (fun _ b edge => Or.inl ⟨b, edge.2.1, edge.2.2, rfl⟩) before
  exact .tail toSender (Or.inr ⟨Or.inr ⟨senderNe, escape⟩, rfl⟩)

theorem level_graft_cone_escape (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (c : C) (a : B c) :
    Reach (levelGraftRelation data) (levelGraftConeVertex c a) (levelGraftFocusTarget data c) := by
  classical
  by_cases root : a = data.root c
  · subst a
    by_cases own : data.ownEscape c = true
    · exact reach_edge (Or.inr ⟨Or.inl ⟨rfl, own⟩, rfl⟩)
    · have outgoing : ∃ b, data.content c (data.root c) b := by
        by_cases existsEdge : ∃ b, data.content c (data.root c) b
        · exact existsEdge
        · exact False.elim (own ((contents c).2.2.2 (fun b edge => existsEdge ⟨b, edge⟩)))
      obtain ⟨b, edge⟩ := outgoing
      have nonroot : b ≠ data.root c := by
        intro same
        subst b
        exact (contents c).2.2.1 _ edge
      exact reach_trans (reach_edge (Or.inl ⟨b, nonroot, edge, rfl⟩))
        (level_graft_nonroot_cone_escape data c (contents c).1 b nonroot)
  · exact level_graft_nonroot_cone_escape data c (contents c).1 a root

theorem level_graft_fed_edge_lift (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) {a b : Option (Sum C F)}
    (edge : levelFedRelation data.assembly a b) :
    Reach (levelGraftRelation data) (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  cases b with
  | none => cases a <;> exact False.elim edge
  | some b =>
      cases a with
      | none => exact reach_edge ⟨b, edge, rfl⟩
      | some a =>
          cases a with
          | inr f => exact reach_edge (Or.inl ⟨b, edge, rfl⟩)
          | inl c =>
              cases b with
              | inr f => exact False.elim edge
              | inl d =>
                  have path := level_graft_cone_escape data contents c (data.root c)
                  have same : levelGraftFocusTarget data c = levelGraftRepresentative data (some (.inl d)) := by
                    change levelGraftRepresentative data ((data.assembly.focus c).map Sum.inl) = _
                    rw [edge]
                    rfl
                  exact same ▸ path

theorem level_graft_fed_path_lift (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) {a b : Option (Sum C F)}
    (path : Reach (levelFedRelation data.assembly) a b) :
    Reach (levelGraftRelation data) (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact reach_trans ih (level_graft_fed_edge_lift data contents edge)

theorem level_graft_flow (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (flow : Flow (levelFedRelation data.assembly) none) : Flow (levelGraftRelation data) none := by
  intro a
  cases a with
  | none => exact .refl
  | some a =>
      cases a with
      | inr f => exact level_graft_fed_path_lift data contents (flow (some (.inr f)))
      | inl a =>
          obtain ⟨c, v⟩ := a
          have entry := level_graft_fed_path_lift data contents (flow (some (.inl c)))
          have inside := reach_mono (fun _ _ edge => edge.2.2)
            (level_graft_cone_flow data c (contents c).1 v)
          exact reach_trans entry inside

end ReducibleFlow.Formal


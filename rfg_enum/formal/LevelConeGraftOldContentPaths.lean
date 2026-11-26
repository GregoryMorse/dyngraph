module
public import LevelConeGraftFreeReturn

@[expose] public section

/-! Lift paths through independently strong old cone contents. The local
zero non-return-degree rule supplies each necessary root escape. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

abbrev LevelGraftOldContentVertex (removed : LevelConeGraftVertex C F B) (c : C) :=
  {a : B c // levelGraftConeVertex c a ≠ removed}

def LevelGraftOldContentSpec (data : LevelConeGraftData C F B)
    (removed : LevelConeGraftVertex C F B) : Prop :=
  ∀ c, levelGraftConeVertex c (data.root c) ≠ removed ∧
    Strong (inducedRelation (data.content c) (fun a => levelGraftConeVertex c a ≠ removed)) ∧
    ((∀ b : LevelGraftOldContentVertex removed c, ¬ data.content c (data.root c) b.val) →
      data.ownEscape c = true)

theorem level_graft_old_content_flow (data : LevelConeGraftData C F B)
    (removed : LevelConeGraftVertex C F B) (oldContents : LevelGraftOldContentSpec data removed)
    (c : C) (a : B c) (surviving : levelGraftConeVertex c a ≠ removed) :
    Reach (deleteVertex (levelGraftRelation data) removed)
      (levelGraftConeVertex c (data.root c)) (levelGraftConeVertex c a) := by
  let root : LevelGraftOldContentVertex removed c := ⟨data.root c, (oldContents c).1⟩
  let target : LevelGraftOldContentVertex removed c := ⟨a, surviving⟩
  have path := reach_root_eraseIncoming_iff.mpr ((oldContents c).2.1 root target)
  exact reach_map (fun b : LevelGraftOldContentVertex removed c => levelGraftConeVertex c b.val)
    (fun p b edge => ⟨p.property, b.property,
      Or.inl ⟨b.val, fun same => edge.1 (Subtype.ext same), edge.2, rfl⟩⟩) path

theorem level_graft_old_content_nonroot_escape (data : LevelConeGraftData C F B)
    (removed : LevelConeGraftVertex C F B) (oldContents : LevelGraftOldContentSpec data removed)
    (c : C) (targetSurvives : levelGraftFocusTarget data c ≠ removed)
    (a : B c) (surviving : levelGraftConeVertex c a ≠ removed) (nonroot : a ≠ data.root c) :
    Reach (deleteVertex (levelGraftRelation data) removed)
      (levelGraftConeVertex c a) (levelGraftFocusTarget data c) := by
  let root : LevelGraftOldContentVertex removed c := ⟨data.root c, (oldContents c).1⟩
  let start : LevelGraftOldContentVertex removed c := ⟨a, surviving⟩
  obtain ⟨xs, path⟩ := reach_has_path ((oldContents c).2.1 start root)
  obtain ⟨sender, escape, senderNe, before⟩ := path_last_avoiding path
    (fun same => nonroot (congrArg Subtype.val same))
  have senderDifferent : sender.val ≠ data.root c := fun same => senderNe (Subtype.ext same)
  have toSender : Reach (deleteVertex (levelGraftRelation data) removed)
      (levelGraftConeVertex c a) (levelGraftConeVertex c sender.val) :=
    reach_map (fun b : LevelGraftOldContentVertex removed c => levelGraftConeVertex c b.val)
      (fun p b edge => ⟨p.property, b.property,
        Or.inl ⟨b.val, fun same => edge.2.1 (Subtype.ext same), edge.2.2, rfl⟩⟩) before
  exact .tail toSender ⟨sender.property, targetSurvives,
    Or.inr ⟨Or.inr ⟨senderDifferent, escape⟩, rfl⟩⟩

theorem level_graft_old_content_escape (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (removed : LevelConeGraftVertex C F B)
    (oldContents : LevelGraftOldContentSpec data removed) (c : C)
    (targetSurvives : levelGraftFocusTarget data c ≠ removed)
    (a : B c) (surviving : levelGraftConeVertex c a ≠ removed) :
    Reach (deleteVertex (levelGraftRelation data) removed)
      (levelGraftConeVertex c a) (levelGraftFocusTarget data c) := by
  classical
  by_cases root : a = data.root c
  · subst a
    by_cases own : data.ownEscape c = true
    · exact reach_edge ⟨surviving, targetSurvives, Or.inr ⟨Or.inl ⟨rfl, own⟩, rfl⟩⟩
    · have outgoing : ∃ b : LevelGraftOldContentVertex removed c, data.content c (data.root c) b.val := by
        by_cases existsEdge : ∃ b : LevelGraftOldContentVertex removed c, data.content c (data.root c) b.val
        · exact existsEdge
        · exact False.elim (own ((oldContents c).2.2 (fun b edge => existsEdge ⟨b, edge⟩)))
      obtain ⟨b, edge⟩ := outgoing
      have nonroot : b.val ≠ data.root c := by
        intro same
        rw [same] at edge
        exact (contents c).2.2.1 _ edge
      have first : Reach (deleteVertex (levelGraftRelation data) removed)
          (levelGraftConeVertex c (data.root c)) (levelGraftConeVertex c b.val) :=
        reach_edge ⟨surviving, b.property, Or.inl ⟨b.val, nonroot, edge, rfl⟩⟩
      exact reach_trans first
        (level_graft_old_content_nonroot_escape data removed oldContents c targetSurvives b.val b.property nonroot)
  · exact level_graft_old_content_nonroot_escape data removed oldContents c targetSurvives a surviving root

theorem level_graft_old_representative_survives (data : LevelConeGraftData C F B)
    (removed : LevelConeGraftVertex C F B) (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed) (node : Option (Sum C F)) :
    levelGraftRepresentative data node ≠ removed := by
  cases node with
  | none => exact rootSurvives
  | some node =>
      cases node with
      | inl c => exact (oldContents c).1
      | inr f => exact freesSurvive f

theorem level_graft_old_fed_edge_lift (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (removed : LevelConeGraftVertex C F B)
    (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed)
    {a b : Option (Sum C F)} (edge : levelFedRelation data.assembly a b) :
    Reach (deleteVertex (levelGraftRelation data) removed)
      (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  have atA := level_graft_old_representative_survives data removed oldContents rootSurvives freesSurvive a
  have atB := level_graft_old_representative_survives data removed oldContents rootSurvives freesSurvive b
  cases b with
  | none => cases a <;> exact False.elim edge
  | some b =>
      cases a with
      | none => exact reach_edge ⟨atA, atB, b, edge, rfl⟩
      | some a =>
          cases a with
          | inr f => exact reach_edge ⟨atA, atB, Or.inl ⟨b, edge, rfl⟩⟩
          | inl c =>
              cases b with
              | inr f => exact False.elim edge
              | inl d =>
                  have same : levelGraftFocusTarget data c = levelGraftRepresentative data (some (.inl d)) := by
                    change levelGraftRepresentative data ((data.assembly.focus c).map Sum.inl) = _
                    rw [edge]
                    rfl
                  rw [← same]
                  exact level_graft_old_content_escape data contents removed oldContents c
                    (same.symm ▸ atB) (data.root c) (oldContents c).1

theorem level_graft_old_fed_path_lift (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (removed : LevelConeGraftVertex C F B)
    (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed)
    {a b : Option (Sum C F)} (path : Reach (levelFedRelation data.assembly) a b) :
    Reach (deleteVertex (levelGraftRelation data) removed)
      (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
      exact reach_trans ih
        (level_graft_old_fed_edge_lift data contents removed oldContents rootSurvives freesSurvive edge)

end ReducibleFlow.Formal


module
public import LevelConeGraftOldStrongness

@[expose] public section

/-! Specialize the old-content path proof to one absorbed physical
return. All other independent cone contents retain their original labels. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_other_cone_survives {c d : C} (r : B c) (a : B d) (different : d ≠ c) :
    (levelGraftConeVertex d a : LevelConeGraftVertex C F B) ≠ levelGraftConeVertex c r := by
  intro same
  have projected := congrArg levelGraftProjection same
  exact different (Sum.inl.inj (Option.some.inj projected))

theorem level_graft_absorbed_return_roots_survive (data : LevelConeGraftData C F B)
    (c : C) (r : B c) (nonroot : r ≠ data.root c) :
    ∀ d, levelGraftConeVertex d (data.root d) ≠ levelGraftConeVertex (F := F) c r := by
  intro d
  classical
  by_cases same : d = c
  · subst d
    intro equal
    exact nonroot (level_graft_cone_vertex_injective c _ _ equal).symm
  · exact level_graft_other_cone_survives r (data.root d) same

theorem level_graft_absorbed_return_old_contents_strong (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (c : C) (r : B c)
    (oldStrong : Strong (inducedRelation (data.content c) (fun a => a ≠ r))) :
    ∀ d, Strong (inducedRelation (data.content d)
      (fun a => levelGraftConeVertex d a ≠ levelGraftConeVertex (F := F) c r)) := by
  intro d
  classical
  by_cases same : d = c
  · subst d
    intro a b
    have atA : a.val ≠ r := fun same => a.property (congrArg (levelGraftConeVertex (F := F) c) same)
    have atB : b.val ≠ r := fun same => b.property (congrArg (levelGraftConeVertex (F := F) c) same)
    have original := (reach_induced_iff (⟨a.val, atA⟩ : {v : B c // v ≠ r}) ⟨b.val, atB⟩).mp
      (oldStrong ⟨a.val, atA⟩ ⟨b.val, atB⟩)
    apply (reach_induced_iff a b).mpr
    exact reach_mono (fun p q edge =>
      ⟨fun equal => edge.1 (level_graft_cone_vertex_injective c p r equal),
        fun equal => edge.2.1 (level_graft_cone_vertex_injective c q r equal), edge.2.2⟩) original
  · intro a b
    apply (reach_induced_iff a b).mpr
    exact reach_mono (fun p q edge =>
      ⟨level_graft_other_cone_survives r p same, level_graft_other_cone_survives r q same, edge⟩)
      ((contents d).1 a.val b.val)

theorem level_graft_absorbed_return_old_content_spec (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (c : C) (r : B c) (nonroot : r ≠ data.root c)
    (oldStrong : Strong (inducedRelation (data.content c) (fun a => a ≠ r)))
    (forced : (∀ b, b ≠ r → ¬ data.content c (data.root c) b) → data.ownEscape c = true) :
    LevelGraftOldContentSpec data (levelGraftConeVertex c r) := by
  intro d
  refine ⟨level_graft_absorbed_return_roots_survive data c r nonroot d,
    level_graft_absorbed_return_old_contents_strong data contents c r oldStrong d, ?_⟩
  intro zero
  classical
  by_cases same : d = c
  · subst d
    apply forced
    intro b retained
    exact zero ⟨b, fun equal => retained (level_graft_cone_vertex_injective c b r equal)⟩
  · apply (contents d).2.2.2
    intro b
    exact zero ⟨b, level_graft_other_cone_survives r b same⟩

theorem level_graft_absorbed_return_old_strong (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (allowed : C → Prop) (assembly : LevelAssemblySpec data.assembly allowed none)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly none data.freeEscape)
    (c : C) (r : B c) (nonroot : r ≠ data.root c)
    (oldStrong : Strong (inducedRelation (data.content c) (fun a => a ≠ r)))
    (forced : (∀ b, b ≠ r → ¬ data.content c (data.root c) b) → data.ownEscape c = true) :
    Strong (inducedRelation (levelGraftRelation data) (fun a => a ≠ levelGraftConeVertex c r)) := by
  exact level_graft_old_strong cones frees data contents (levelGraftConeVertex c r)
    (level_graft_absorbed_return_old_content_spec data contents c r nonroot oldStrong forced)
    (by intro same; cases same) (fun _ same => by cases same) allowed none assembly escapeRule

theorem level_graft_absorbed_return_only_entry (data : LevelConeGraftData C F B)
    (c : C) (r : B c) (nonroot : r ≠ data.root c) (focus : data.assembly.focus c = none)
    (returnOnlyEntry : ∀ b, data.content c r b ↔ b = data.root c)
    (b : LevelConeGraftVertex C F B) :
    levelGraftRelation data (levelGraftConeVertex c r) b ↔ b = none := by
  have target : levelGraftFocusTarget data c = none := by
    simp only [levelGraftFocusTarget, focus, Option.map_none, levelGraftRepresentative]
  constructor
  · rintro (⟨a, different, edge, _⟩ | ⟨_, same⟩)
    · exact False.elim (different ((returnOnlyEntry a).mp edge))
    · exact same.trans target
  · intro same
    exact Or.inr ⟨Or.inr ⟨nonroot, (returnOnlyEntry (data.root c)).mpr rfl⟩, same.trans target.symm⟩

end ReducibleFlow.Formal


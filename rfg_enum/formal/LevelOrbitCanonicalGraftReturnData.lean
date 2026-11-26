module
public import LevelOrbitCanonicalGraftEscapes

@[expose] public section

/-! An actual physical return supplies the independent old recursive
content constraints and forced non-return-degree escape choices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_orbit_graft_content_survives_iff {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) (x : LevelOrbitConeRoot E h seeds) (a : LevelConeContentVertex E h x.val) (r : V) :
    (levelGraftConeVertex x a : LevelOrbitGraftVertex E h seeds) ≠ levelOrbitGraftEncode E h seeds r ↔ a.val ≠ r := by
  constructor
  · intro surviving same
    apply surviving
    rw [← level_orbit_graft_encode_cone flow x a, same]
  · intro surviving same
    have projected := congrArg levelOrbitGraftDecode same
    rw [level_orbit_graft_decode_encode] at projected
    exact surviving projected

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "data" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid

theorem level_orbit_canonical_graft_return_roots_survive (r : V) (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r) (x : LevelOrbitConeRoot E h seeds) :
    levelGraftConeVertex x ((data).root x) ≠ levelOrbitGraftEncode E h seeds r :=
  (level_orbit_graft_content_survives_iff (strong h) x ((data).root x) r).mpr
    (level_orbit_selected_cone_root_not_return rootSurvives oldStrong seedNotReturn x)

theorem level_orbit_canonical_graft_old_content_strong (r : V) (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r) (x : LevelOrbitConeRoot E h seeds) :
    Strong (inducedRelation ((data).content x)
      (fun a => levelGraftConeVertex x a ≠ levelOrbitGraftEncode E h seeds r)) := by
  classical
  by_cases member : DominatorCone E h x.val r
  · let returned : LevelConeContentVertex E h x.val := ⟨r, member⟩
    have nonroot : returned.val ≠ x.val :=
      Ne.symm (level_orbit_selected_cone_root_not_return rootSurvives oldStrong seedNotReturn x)
    have contentOld := level_cone_content_without_return_strong strong flat
      (level_orbit_selected_focus_spec vertices complete strong flat seedValid x) returned nonroot oldStrong
    intro a b
    have atA : a.val ≠ returned := by
      intro same
      have survives := (level_orbit_graft_content_survives_iff (strong h) x a.val r).mp a.property
      exact survives (congrArg Subtype.val same)
    have atB : b.val ≠ returned := by
      intro same
      have survives := (level_orbit_graft_content_survives_iff (strong h) x b.val r).mp b.property
      exact survives (congrArg Subtype.val same)
    have original := (reach_induced_iff (⟨a.val, atA⟩ : {v : LevelConeContentVertex E h x.val // v ≠ returned})
      ⟨b.val, atB⟩).mp (contentOld ⟨a.val, atA⟩ ⟨b.val, atB⟩)
    apply (reach_induced_iff a b).mpr
    exact reach_mono (fun p q edge =>
      ⟨(level_orbit_graft_content_survives_iff (strong h) x p r).mpr
          (fun same => edge.1 (Subtype.ext same)),
        (level_orbit_graft_content_survives_iff (strong h) x q r).mpr
          (fun same => edge.2.1 (Subtype.ext same)), edge.2.2⟩) original
  · have survives : ∀ a : LevelConeContentVertex E h x.val,
        levelGraftConeVertex x a ≠ levelOrbitGraftEncode E h seeds r := by
      intro a
      apply (level_orbit_graft_content_survives_iff (strong h) x a r).mpr
      intro same
      exact member (same ▸ a.property)
    intro a b
    apply (reach_induced_iff a b).mpr
    exact reach_mono (fun p q edge => ⟨survives p, survives q, edge⟩)
      (level_orbit_cone_content_strong vertices complete strong flat seedValid x a.val b.val)

theorem level_orbit_canonical_graft_old_content_spec (r : V) (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r) :
    LevelGraftOldContentSpec data (levelOrbitGraftEncode E h seeds r) := by
  intro x
  refine ⟨level_orbit_canonical_graft_return_roots_survive vertices complete strong flat seedValid
    r rootSurvives oldStrong seedNotReturn x,
    level_orbit_canonical_graft_old_content_strong vertices complete strong flat seedValid
      r rootSurvives oldStrong seedNotReturn x, ?_⟩
  intro zero
  apply (level_orbit_canonical_graft_own_escape_iff vertices complete strong flat seedValid x).mpr
  apply level_cone_content_zero_nonreturn_degree_root_escape strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x)
    (level_orbit_selected_cone_root_not_return rootSurvives oldStrong seedNotReturn x)
    rootSurvives oldStrong
  intro b surviving
  exact zero ⟨b, (level_orbit_graft_content_survives_iff (strong h) x b r).mpr surviving⟩

end ReducibleFlow.Formal


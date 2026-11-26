module
public import LevelConeContentCycleLift

@[expose] public section

/-! Literal marked-root validity transfers to the recursive content of
an actual selected cone. No everywhere-validity hypothesis is required. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_hu_forward (listing : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (root : LevelConeContentVertex E h x) (valid : T1T2Collapse E root.val) :
    HUreducible (levelConeContentRelation E h x e) root := by
  apply cycle_headers_hu
  intro a xs cycle
  have rootIn := flat_cycle_contains_root (level_cone_content_flat focus.1 flat) cycle
  have contentRootImage : levelConeContentProjection E h x x = levelConeContentRoot E h x :=
    level_cone_content_projection_inside (levelConeContentRoot E h x)
  have nonempty : ∃ v, levelConeContentProjection E h x v ∈ xs :=
    ⟨x, contentRootImage.symm ▸ rootIn⟩
  obtain ⟨d, member, _, dominates⟩ := reducible_strong_set_header listing.elements listing.complete
    valid nonempty (level_cone_content_cycle_preimage_strong strong flat focus cycle)
  refine ⟨levelConeContentProjection E h x d, member, ?_⟩
  intro v hit
  have actualMember : levelConeContentProjection E h x v.val ∈ xs := by
    rw [level_cone_content_projection_inside]
    exact hit
  exact level_cone_content_dominates_pushforward strong focus root v (dominates v.val actualMember)

theorem level_cone_content_valid_forward (listing : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (root : LevelConeContentVertex E h x) (valid : T1T2Collapse E root.val) :
    T1T2Collapse (levelConeContentRelation E h x e) root :=
  (finite_collapse_iff_hu (levelConeContentListing listing E h x).elements
    (levelConeContentListing listing E h x).complete
    (level_cone_content_strong strong flat focus root)).mpr
      (level_cone_content_hu_forward listing strong flat focus root valid)

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

noncomputable def levelOrbitConeContentRelation (x : LevelOrbitConeRoot E h seeds) :
    LevelConeContentVertex E h x.val → LevelConeContentVertex E h x.val → Prop :=
  levelConeContentRelation E h x.val
    (levelOrbitFocusTarget (levelOrbitSelectedFocus vertices complete strong flat seedValid x))

local notation "content" => levelOrbitConeContentRelation vertices complete strong flat seedValid

theorem level_orbit_cone_content_strong (x : LevelOrbitConeRoot E h seeds) : Strong (content x) :=
  level_cone_content_strong strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x)

theorem level_orbit_cone_content_flat (x : LevelOrbitConeRoot E h seeds) :
    Acyclic (deleteVertex (content x) (levelConeContentRoot E h x.val)) :=
  level_cone_content_flat x.property.1.1 flat

theorem level_orbit_cone_content_loopless (x : LevelOrbitConeRoot E h seeds) :
    ∀ a, ¬ content x a a := level_cone_content_loopless x.property.1.1 flat

theorem level_orbit_cone_content_seed_valid (listing : FiniteListing V)
    (x : LevelOrbitConeRoot E h seeds) (mark : LevelConeContentVertex E h x.val)
    (seed : seeds mark.val) : T1T2Collapse (content x) mark :=
  level_cone_content_valid_forward listing strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x)
    mark (seedValid mark.val seed)

end ReducibleFlow.Formal


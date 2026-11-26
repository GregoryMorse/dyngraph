module
public import LevelConeGraftCanonicalCones
public import LabelIso

@[expose] public section

/-! Exact inverse label maps between independent graft data and the
canonically extracted cone roots, residual frees and actual cone fibers. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

variable (cones : FiniteListing C) (data : LevelConeGraftData C F B)
  (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
  (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)

def levelGraftCanonicalRoot (c : C) :
    LevelOrbitConeRoot (levelGraftRelation data) none (levelGraftSeeds marks) :=
  ⟨levelGraftConeVertex c (data.root c),
    level_graft_cone_root_maximal_marked_orbit cones data contents marks ret assembly c⟩

noncomputable def levelGraftCanonicalRootIndex
    (root : LevelOrbitConeRoot (levelGraftRelation data) none (levelGraftSeeds marks)) : C :=
  Classical.choose ((level_graft_maximal_marked_orbit_iff cones data contents marks ret assembly root.val).mp
    root.property)

theorem level_graft_canonical_root_index_spec
    (root : LevelOrbitConeRoot (levelGraftRelation data) none (levelGraftSeeds marks)) :
    root.val = levelGraftConeVertex (levelGraftCanonicalRootIndex cones data contents marks ret assembly root)
      (data.root (levelGraftCanonicalRootIndex cones data contents marks ret assembly root)) :=
  Classical.choose_spec
    ((level_graft_maximal_marked_orbit_iff cones data contents marks ret assembly root.val).mp root.property)

theorem level_graft_canonical_root_index_forward (c : C) :
    levelGraftCanonicalRootIndex cones data contents marks ret assembly
      (levelGraftCanonicalRoot cones data contents marks ret assembly c) = c := by
  have image := level_graft_canonical_root_index_spec cones data contents marks ret assembly
    (levelGraftCanonicalRoot cones data contents marks ret assembly c)
  have projected := congrArg levelGraftProjection image
  exact (Sum.inl.inj (Option.some.inj projected)).symm

noncomputable def levelGraftCanonicalRootLabels :
    LabelIso C (LevelOrbitConeRoot (levelGraftRelation data) none (levelGraftSeeds marks)) where
  forward := levelGraftCanonicalRoot cones data contents marks ret assembly
  backward := levelGraftCanonicalRootIndex cones data contents marks ret assembly
  left_inverse := level_graft_canonical_root_index_forward cones data contents marks ret assembly
  right_inverse := fun root => Subtype.ext
    (level_graft_canonical_root_index_spec cones data contents marks ret assembly root).symm

def levelGraftCanonicalFree (f : F) :
    LevelOrbitFreeLabel (levelGraftRelation data) none (levelGraftSeeds marks) :=
  ⟨levelGraftFreeVertex f, (level_graft_orbit_free_iff cones data contents marks ret assembly _).mpr ⟨f, rfl⟩⟩

noncomputable def levelGraftCanonicalFreeIndex
    (free : LevelOrbitFreeLabel (levelGraftRelation data) none (levelGraftSeeds marks)) : F :=
  Classical.choose ((level_graft_orbit_free_iff cones data contents marks ret assembly free.val).mp free.property)

theorem level_graft_canonical_free_index_spec
    (free : LevelOrbitFreeLabel (levelGraftRelation data) none (levelGraftSeeds marks)) :
    free.val = levelGraftFreeVertex (levelGraftCanonicalFreeIndex cones data contents marks ret assembly free) :=
  Classical.choose_spec ((level_graft_orbit_free_iff cones data contents marks ret assembly free.val).mp free.property)

theorem level_graft_canonical_free_index_forward (f : F) :
    levelGraftCanonicalFreeIndex cones data contents marks ret assembly
      (levelGraftCanonicalFree cones data contents marks ret assembly f) = f := by
  have image := level_graft_canonical_free_index_spec cones data contents marks ret assembly
    (levelGraftCanonicalFree cones data contents marks ret assembly f)
  have projected := congrArg levelGraftProjection image
  exact (Sum.inr.inj (Option.some.inj projected)).symm

noncomputable def levelGraftCanonicalFreeLabels :
    LabelIso F (LevelOrbitFreeLabel (levelGraftRelation data) none (levelGraftSeeds marks)) where
  forward := levelGraftCanonicalFree cones data contents marks ret assembly
  backward := levelGraftCanonicalFreeIndex cones data contents marks ret assembly
  left_inverse := level_graft_canonical_free_index_forward cones data contents marks ret assembly
  right_inverse := fun free => Subtype.ext
    (level_graft_canonical_free_index_spec cones data contents marks ret assembly free).symm

noncomputable def levelGraftContentLabels (c : C) :
    LabelIso (B c) (LevelConeContentVertex (levelGraftRelation data) none
      (levelGraftConeVertex c (data.root c))) where
  forward := fun a => ⟨levelGraftConeVertex c a,
    (level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c _).mpr rfl⟩
  backward := fun a => levelGraftFiberRead data c a.val
  left_inverse := fun a => level_graft_fiber_read_cone data c a
  right_inverse := fun a => Subtype.ext (level_graft_fiber_read_spec data c a.val
    ((level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c a.val).mp a.property))

end ReducibleFlow.Formal


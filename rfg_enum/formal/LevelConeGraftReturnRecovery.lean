module
public import LevelConeGraftAbsorbedReturn
public import LevelConeGraftCanonicalLabels

@[expose] public section

/-! Exact free escape-bit and physical-return position recovery under
the actual canonical marked-orbit decomposition of the graft. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_free_escape_bit_iff (data : LevelConeGraftData C F B) (f : F) :
    levelGraftRelation data (levelGraftFreeVertex f) none ↔ data.freeEscape f = true := by
  constructor
  · rintro (⟨node, _, same⟩ | ⟨own, _⟩)
    · exact False.elim (level_graft_representative_nonroot data node same.symm)
    · exact own
  · intro own
    exact Or.inr ⟨own, rfl⟩

theorem level_graft_free_return_position_recovered (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop) (r : F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) (some r)) :
    levelOrbitAssemblyFreeReturn (levelGraftRelation data) none (levelGraftSeeds marks)
      (some (levelGraftFreeVertex r)) =
      some (levelGraftCanonicalFree cones data contents marks (some r) assembly r) := by
  apply (level_orbit_assembly_free_return_some_iff _ _).mpr
  rfl

theorem level_graft_absorbed_return_position_recovered (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) none)
    (c : C) (r : B c) :
    levelOrbitAssemblyFreeReturn (levelGraftRelation data) none (levelGraftSeeds marks)
      (some (levelGraftConeVertex c r)) = none := by
  apply (level_orbit_assembly_free_return_none_iff _ (by
    intro a returned
    have same := Option.some.inj returned
    rw [← same]
    intro impossible
    cases impossible)).mpr
  right
  refine ⟨levelGraftConeVertex c r, rfl, ?_⟩
  exact (level_graft_marked_cone_covered_iff cones data contents marks none assembly _).mpr ⟨c, rfl⟩

theorem level_graft_absorbed_return_unique_cone (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) none)
    (c d : C) (r : B c) :
    DominatorCone (levelGraftRelation data) none
      (levelGraftCanonicalRoot cones data contents marks none assembly d).val (levelGraftConeVertex c r) ↔
      d = c := by
  change DominatorCone (levelGraftRelation data) none (levelGraftConeVertex d (data.root d))
    (levelGraftConeVertex c r) ↔ _
  rw [level_graft_dominator_cone_exact data contents assembly.2.2.2.2 d]
  constructor
  · intro member
    exact (Sum.inl.inj (Option.some.inj member)).symm
  · intro same
    subst d
    rfl

end ReducibleFlow.Formal


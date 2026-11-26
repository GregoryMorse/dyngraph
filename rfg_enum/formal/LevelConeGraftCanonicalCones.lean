module
public import LevelConeGraftOrbitContainment

@[expose] public section

/-! The supplied cone roots are exactly the maximal roots of the actual
marked focus-orbit closure. This recovers the canonical decomposition. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_cone_root_maximal_marked_orbit (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret) (c : C) :
    LevelMaximalOrbitCone (levelGraftRelation data) none (levelGraftSeeds marks)
      (levelGraftConeVertex c (data.root c)) := by
  refine ⟨level_graft_cone_root_in_marked_orbit cones data contents marks ret assembly c, ?_⟩
  intro a orbit dom
  obtain ⟨d, member⟩ := level_graft_marked_orbit_in_fiber data contents assembly.1
    assembly.2.2.2.2 marks orbit
  have ancestor := (level_graft_dominator_cone_exact data contents assembly.2.2.2.2 d a).mpr member
  have inside := (level_graft_dominator_cone_exact data contents assembly.2.2.2.2 d
    (levelGraftConeVertex c (data.root c))).mp (dominates_trans ancestor dom)
  have same : c = d := Sum.inl.inj (Option.some.inj inside)
  subst d
  have flow := level_graft_flow data contents assembly.2.2.2.2.1
  exact dominates_antisymm (flow (levelGraftConeVertex c (data.root c))) dom
    ((level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c a).mpr member)

theorem level_graft_maximal_marked_orbit_iff (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (a : LevelConeGraftVertex C F B) :
    LevelMaximalOrbitCone (levelGraftRelation data) none (levelGraftSeeds marks) a ↔
      ∃ c, a = levelGraftConeVertex c (data.root c) := by
  constructor
  · intro selected
    obtain ⟨c, member⟩ := level_graft_marked_orbit_in_fiber data contents assembly.1
      assembly.2.2.2.2 marks selected.1
    have rootOrbit := level_graft_cone_root_in_marked_orbit cones data contents marks ret assembly c
    have dominates := (level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c a).mpr member
    exact ⟨c, (selected.2 _ rootOrbit dominates).symm⟩
  · rintro ⟨c, rfl⟩
    exact level_graft_cone_root_maximal_marked_orbit cones data contents marks ret assembly c

theorem level_graft_marked_cone_covered_iff (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (a : LevelConeGraftVertex C F B) :
    LevelOrbitConeCovered (levelGraftRelation data) none (levelGraftSeeds marks) a ↔
      ∃ c, LevelGraftFiber c a := by
  constructor
  · rintro ⟨root, selected, member⟩
    obtain ⟨c, same⟩ := (level_graft_maximal_marked_orbit_iff cones data contents marks ret assembly root).mp selected
    subst root
    exact ⟨c, (level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c a).mp member⟩
  · rintro ⟨c, member⟩
    exact ⟨levelGraftConeVertex c (data.root c),
      level_graft_cone_root_maximal_marked_orbit cones data contents marks ret assembly c,
      (level_graft_dominator_cone_exact data contents assembly.2.2.2.2 c a).mpr member⟩

theorem level_graft_orbit_free_iff (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (a : LevelConeGraftVertex C F B) :
    LevelOrbitFree (levelGraftRelation data) none (levelGraftSeeds marks) a ↔
      ∃ f, a = levelGraftFreeVertex f := by
  constructor
  · intro free
    cases a with
    | none => exact False.elim (free.1 rfl)
    | some a =>
        cases a with
        | inr f => exact ⟨f, rfl⟩
        | inl a => exact False.elim (free.2
            ((level_graft_marked_cone_covered_iff cones data contents marks ret assembly _).mpr ⟨a.fst, rfl⟩))
  · rintro ⟨f, rfl⟩
    refine ⟨?_, ?_⟩
    · intro same
      cases same
    · intro covered
      obtain ⟨c, member⟩ := (level_graft_marked_cone_covered_iff cones data contents marks ret assembly _).mp covered
      cases member

end ReducibleFlow.Formal


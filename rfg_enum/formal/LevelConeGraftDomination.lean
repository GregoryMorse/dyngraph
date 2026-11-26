module
public import LevelConeGraftRestrictedPaths

@[expose] public section

/-! Original assembly deletion coverage proves that the independently
grafted content fibers are exactly their actual dominator cones. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_avoids_whole_fiber (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    (c : C) (target : LevelConeGraftVertex C F B) (outside : ¬ LevelGraftFiber c target) :
    Reach (inside (levelGraftRelation data) (fun a => ¬ LevelGraftFiber c a)) none target := by
  have deleted := coverage.2 (some (.inl c)) True.intro (levelGraftProjection target) outside
  have restricted : Reach (inside (levelFedRelation data.assembly)
      (fun node => node ≠ some (.inl c))) none (levelGraftProjection target) :=
    reach_mono (fun _ _ edge => ⟨edge.1, edge.2.1, edge.2.2⟩) deleted
  have lifted := level_graft_fed_path_lift_restricted data contents restricted
  cases target with
  | none => exact .refl
  | some target =>
      cases target with
      | inr f => exact lifted
      | inl target =>
          obtain ⟨d, a⟩ := target
          have disjoint : ∀ v : LevelConeGraftVertex C F B,
              LevelGraftFiber d v → ¬ LevelGraftFiber c v := by
            intro v inD inC
            have same : d = c := Sum.inl.inj (Option.some.inj (inD.symm.trans inC))
            subst d
            exact outside rfl
          have within := level_graft_cone_flow data d (contents d).1 a
          have extension : Reach (inside (levelGraftRelation data) (fun v => ¬ LevelGraftFiber c v))
              (levelGraftConeVertex d (data.root d)) (levelGraftConeVertex d a) := reach_mono
            (fun _ _ edge => ⟨disjoint _ edge.1, disjoint _ edge.2.1, edge.2.2⟩) within
          exact reach_trans lifted extension

theorem level_graft_deleted_cone_root_reach (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    (c : C) (target : LevelConeGraftVertex C F B) (outside : ¬ LevelGraftFiber c target) :
    Reach (deleteVertex (levelGraftRelation data) (levelGraftConeVertex c (data.root c))) none target := by
  apply reach_mono (h := level_graft_avoids_whole_fiber data contents coverage c target outside)
  intro a b edge
  refine ⟨?_, ?_, edge.2.2⟩
  · intro same
    apply edge.1
    rw [same]
    rfl
  · intro same
    apply edge.2.1
    rw [same]
    rfl

theorem level_graft_dominator_cone_exact (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    (c : C) (target : LevelConeGraftVertex C F B) :
    DominatorCone (levelGraftRelation data) none (levelGraftConeVertex c (data.root c)) target ↔
      LevelGraftFiber c target := by
  constructor
  · intro dom
    classical
    by_cases member : LevelGraftFiber c target
    · exact member
    · have path := level_graft_deleted_cone_root_reach data contents coverage c target member
      rcases dom with atRoot | atTarget | noPath
      · cases atRoot
      · apply False.elim
        apply member
        rw [← atTarget]
        rfl
      · exact False.elim (noPath path)
  · exact level_graft_fiber_dominates data c

end ReducibleFlow.Formal


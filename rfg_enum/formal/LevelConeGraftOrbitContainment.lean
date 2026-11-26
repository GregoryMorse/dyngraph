module
public import LevelConeGraftMarkedRoots

@[expose] public section

/-! Actual focus steps from internal marks stay in supplied cones or
reach the level entry. Ordinary free labels never enter the marked orbit. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_fiber_focus_step (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    (c : C) {a b : LevelConeGraftVertex C F B} (member : LevelGraftFiber c a)
    (step : ConeFocus (levelGraftRelation data) none a b) (nonroot : b ≠ none) :
    ∃ d, LevelGraftFiber d b := by
  classical
  by_cases remains : LevelGraftFiber c b
  · exact ⟨c, remains⟩
  · have ancestor := (level_graft_dominator_cone_exact data contents coverage c a).mpr member
    obtain ⟨sender, inSmall, edge⟩ := step.2.2.1
    have inLarge : DominatorCone (levelGraftRelation data) none
        (levelGraftConeVertex c (data.root c)) sender := dominates_trans ancestor inSmall
    have outside : ¬ DominatorCone (levelGraftRelation data) none
        (levelGraftConeVertex c (data.root c)) b :=
      fun hit => remains ((level_graft_dominator_cone_exact data contents coverage c b).mp hit)
    have outer := level_graft_cone_focus data contents focus coverage c
    have same : b = levelGraftFocusTarget data c := outer.2.2.2 sender b inLarge outside edge
    cases target : data.assembly.focus c with
    | none =>
        have atEntry : b = none := by
          simpa only [levelGraftFocusTarget, target, Option.map_none, levelGraftRepresentative] using same
        exact False.elim (nonroot atEntry)
    | some d =>
        refine ⟨d, ?_⟩
        change levelGraftProjection b = some (.inl d)
        rw [same, level_graft_projection_focus, target]
        rfl

theorem level_graft_focus_path_stays_in_fibers (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    {a b : LevelConeGraftVertex C F B} (start : ∃ c, LevelGraftFiber c a)
    (path : Reach (ConeFocus (levelGraftRelation data) none) a b) :
    b = none ∨ ∃ c, LevelGraftFiber c b := by
  induction path with
  | refl => exact Or.inr start
  | @tail p q _ step ih =>
      classical
      by_cases atEntry : q = none
      · exact Or.inl atEntry
      · rcases ih with stopped | ⟨c, member⟩
        · exact False.elim (step.1 stopped)
        · exact Or.inr (level_graft_fiber_focus_step data contents focus coverage c member step atEntry)

theorem level_graft_marked_orbit_in_fiber (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    (marks : ∀ c, B c → Prop) {a : LevelConeGraftVertex C F B}
    (orbit : LevelMarkedOrbit (levelGraftRelation data) none (levelGraftSeeds marks) a) :
    ∃ c, LevelGraftFiber c a := by
  obtain ⟨different, s, seed, path⟩ := orbit
  rcases level_graft_focus_path_stays_in_fibers data contents focus coverage
      (level_graft_seed_in_fiber marks seed) path with stopped | member
  · exact False.elim (different stopped)
  · exact member

end ReducibleFlow.Formal


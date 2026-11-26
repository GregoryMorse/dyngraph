module
public import LevelConeGraftDomination

@[expose] public section

/-! Recover the actual unique focus of every prescribed graft cone from
the original assembly's focus and derived domination/deletion coverage. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_cone_focus (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode) (c : C) :
    ConeFocus (levelGraftRelation data) none (levelGraftConeVertex c (data.root c))
      (levelGraftFocusTarget data c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro same
    cases same
  · intro member
    exact level_graft_focus_outside_fiber data focus c
      ((level_graft_dominator_cone_exact data contents coverage c _).mp member)
  · have path := level_graft_cone_escape data contents c (data.root c)
    obtain ⟨a, b, source, outside, edge, _⟩ := first_entry
      (S := fun v => ¬ LevelGraftFiber c v) path
      (fun absent => absent rfl) (level_graft_focus_outside_fiber data focus c)
    have member : LevelGraftFiber c a := Classical.byContradiction source
    have same := level_graft_fiber_exit data c member outside edge
    refine ⟨a, (level_graft_dominator_cone_exact data contents coverage c a).mpr member, ?_⟩
    rw [← same]
    exact edge
  · intro a b member outside edge
    apply level_graft_fiber_exit data c
      ((level_graft_dominator_cone_exact data contents coverage c a).mp member)
    · intro hit
      exact outside ((level_graft_dominator_cone_exact data contents coverage c b).mpr hit)
    · exact edge

theorem level_graft_cone_focus_iff (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    (c : C) (target : LevelConeGraftVertex C F B) :
    ConeFocus (levelGraftRelation data) none (levelGraftConeVertex c (data.root c)) target ↔
      target = levelGraftFocusTarget data c := by
  constructor
  · intro actual
    exact cone_focus_unique actual (level_graft_cone_focus data contents focus coverage c)
  · intro same
    rw [same]
    exact level_graft_cone_focus data contents focus coverage c

end ReducibleFlow.Formal


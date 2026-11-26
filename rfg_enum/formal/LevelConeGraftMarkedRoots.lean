module
public import LevelConeGraftFocus

@[expose] public section

/-! Marks and child entries are actual predicates on the independent
content labels. Portal targeting makes every supplied cone root an orbit
descendant of a root carrying one of those seed labels. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

def levelGraftSeeds (marks : ∀ c, B c → Prop) : LevelConeGraftVertex C F B → Prop
  | none => False
  | some (.inl a) => marks a.fst a.snd
  | some (.inr _) => False

def levelGraftAllowedRoots (data : LevelConeGraftData C F B) (marks : ∀ c, B c → Prop) (c : C) : Prop :=
  marks c (data.root c)

theorem level_graft_seed_in_fiber (marks : ∀ c, B c → Prop)
    {a : LevelConeGraftVertex C F B} (seed : levelGraftSeeds marks a) : ∃ c, LevelGraftFiber c a := by
  cases a with
  | none => exact False.elim seed
  | some a =>
      cases a with
      | inr f => exact False.elim seed
      | inl a => exact ⟨a.fst, rfl⟩

theorem level_focus_reached_from_allowed (cones : FiniteListing C) (data : LevelAssemblyData C F)
    (allowed : C → Prop) (ret : Option F) (assembly : LevelAssemblySpec data allowed ret) (c : C) :
    ∃ a, allowed a ∧ Reach (levelFocusRelation data) a c := by
  obtain ⟨a, path, source⟩ := finite_acyclic_source
    (S := fun a => Reach (levelFocusRelation data) a c)
    cones.elements cones.complete assembly.1 ⟨c, .refl⟩
  refine ⟨a, ?_, path⟩
  classical
  by_cases marked : allowed a
  · exact marked
  · obtain ⟨b, incoming⟩ := assembly.2.2.2.1 a marked
    exact False.elim (source b (reach_trans (reach_edge incoming) path) incoming)

theorem level_graft_focus_path_lift (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode)
    {a b : C} (path : Reach (levelFocusRelation data.assembly) a b) :
    Reach (ConeFocus (levelGraftRelation data) none)
      (levelGraftConeVertex a (data.root a)) (levelGraftConeVertex b (data.root b)) := by
  induction path with
  | refl => exact .refl
  | @tail c d _ step ih =>
      change data.assembly.focus c = some d at step
      have actual := level_graft_cone_focus data contents focus coverage c
      have next : ConeFocus (levelGraftRelation data) none
          (levelGraftConeVertex c (data.root c)) (levelGraftConeVertex d (data.root d)) := by
        simpa only [levelGraftFocusTarget, step, Option.map_some, levelGraftRepresentative] using actual
      exact .tail ih next

theorem level_graft_cone_root_in_marked_orbit (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret) (c : C) :
    LevelMarkedOrbit (levelGraftRelation data) none (levelGraftSeeds marks)
      (levelGraftConeVertex c (data.root c)) := by
  obtain ⟨a, marked, path⟩ := level_focus_reached_from_allowed cones data.assembly
    (levelGraftAllowedRoots data marks) ret assembly c
  refine ⟨?_, levelGraftConeVertex a (data.root a), marked, ?_⟩
  · intro same
    cases same
  · exact level_graft_focus_path_lift data contents assembly.1 assembly.2.2.2.2 path

end ReducibleFlow.Formal


module
public import LevelConeGraftOldContentPaths

@[expose] public section

/-! Independently strong old recursive contents give strongness of the
surviving graft, with no assumed ambient deletion certificate. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_old_flow (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (removed : LevelConeGraftVertex C F B)
    (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed)
    (flow : Flow (levelFedRelation data.assembly) none) :
    ∀ a, a ≠ removed → Reach (deleteVertex (levelGraftRelation data) removed) none a := by
  intro a surviving
  cases a with
  | none => exact .refl
  | some a =>
      cases a with
      | inr f =>
          exact level_graft_old_fed_path_lift data contents removed oldContents rootSurvives freesSurvive
            (flow (some (.inr f)))
      | inl a =>
          obtain ⟨c, v⟩ := a
          have entry := level_graft_old_fed_path_lift data contents removed oldContents rootSurvives freesSurvive
            (flow (some (.inl c)))
          exact reach_trans entry (level_graft_old_content_flow data removed oldContents c v surviving)

theorem level_graft_old_cones_return (cones : FiniteListing C) (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (removed : LevelConeGraftVertex C F B)
    (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed)
    (focus : Acyclic (levelFocusRelation data.assembly)) :
    ∀ c, ∀ a : B c, levelGraftConeVertex c a ≠ removed →
      Reach (deleteVertex (levelGraftRelation data) removed) (levelGraftConeVertex c a) none := by
  let wf := finite_acyclic_wellFounded cones.elements cones.complete (acyclic_reverse focus)
  intro c
  apply wf.induction c
  intro d ih a surviving
  have targetSurvives := level_graft_old_representative_survives data removed oldContents
    rootSurvives freesSurvive ((data.assembly.focus d).map Sum.inl)
  have first := level_graft_old_content_escape data contents removed oldContents d targetSurvives a surviving
  cases next : data.assembly.focus d with
  | none =>
      simpa only [levelGraftFocusTarget, next, Option.map_none, levelGraftRepresentative] using first
  | some e =>
      have toNext : Reach (deleteVertex (levelGraftRelation data) removed)
          (levelGraftConeVertex d a) (levelGraftConeVertex e (data.root e)) := by
        simpa only [levelGraftFocusTarget, next, Option.map_some, levelGraftRepresentative] using first
      exact reach_trans toNext (ih e next (data.root e) (oldContents e).1)

theorem level_graft_old_frees_return (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (removed : LevelConeGraftVertex C F B) (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (freeGraph : Acyclic (levelFreeRelation data.assembly)) (ret : Option F)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape) :
    ∀ f, Reach (deleteVertex (levelGraftRelation data) removed) (levelGraftFreeVertex f) none := by
  let wf := finite_acyclic_wellFounded frees.elements frees.complete (acyclic_reverse freeGraph)
  intro f
  apply wf.induction f
  intro a ih
  classical
  by_cases own : data.freeEscape a = true
  · exact reach_edge ⟨freesSurvive a, rootSurvives, Or.inr ⟨own, rfl⟩⟩
  · have outgoing : ∃ node, data.assembly.freeEdges a node := by
      by_cases existsEdge : ∃ node, data.assembly.freeEdges a node
      · exact existsEdge
      · have zero := (level_nonreturn_degree_zero cones frees data.assembly ret a).mpr
          (fun node _ edge => existsEdge ⟨node, edge⟩)
        exact False.elim (own (escapeRule a zero))
    obtain ⟨node, edge⟩ := outgoing
    have first : Reach (deleteVertex (levelGraftRelation data) removed)
        (levelGraftFreeVertex a) (levelGraftRepresentative data (some node)) :=
      reach_edge ⟨freesSurvive a,
        level_graft_old_representative_survives data removed oldContents rootSurvives freesSurvive (some node),
        Or.inl ⟨node, edge, rfl⟩⟩
    cases node with
    | inl c =>
        exact reach_trans first (level_graft_old_cones_return cones data contents removed oldContents
          rootSurvives freesSurvive focus c (data.root c) (oldContents c).1)
    | inr b => exact reach_trans first (ih b edge)

theorem level_graft_old_strong (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (removed : LevelConeGraftVertex C F B) (oldContents : LevelGraftOldContentSpec data removed)
    (rootSurvives : (none : LevelConeGraftVertex C F B) ≠ removed)
    (freesSurvive : ∀ f, levelGraftFreeVertex f ≠ removed) (allowed : C → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly allowed ret)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape) :
    Strong (inducedRelation (levelGraftRelation data) (fun a => a ≠ removed)) := by
  have toEntry : ∀ a, a ≠ removed → Reach (deleteVertex (levelGraftRelation data) removed) a none := by
    intro a surviving
    cases a with
    | none => exact .refl
    | some a =>
        cases a with
        | inr f =>
            exact level_graft_old_frees_return cones frees data contents removed oldContents rootSurvives
              freesSurvive assembly.1 assembly.2.1 ret escapeRule f
        | inl a =>
            exact level_graft_old_cones_return cones data contents removed oldContents rootSurvives
              freesSurvive assembly.1 a.fst a.snd surviving
  intro a b
  apply (reach_induced_iff a b).mpr
  exact reach_trans (toEntry a.val a.property)
    (level_graft_old_flow data contents removed oldContents rootSurvives freesSurvive
      assembly.2.2.2.2.1 b.val b.property)

end ReducibleFlow.Formal


module
public import LevelConeGraftConnectivity

@[expose] public section

/-! The finite focus/free DAGs resolve every vertex to the level entry.
Together with actual fed coverage this proves strongness of the graft. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_cones_return (cones : FiniteListing C) (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (focus : Acyclic (levelFocusRelation data.assembly)) :
    ∀ c, ∀ a : B c, Reach (levelGraftRelation data) (levelGraftConeVertex c a) none := by
  let wf := finite_acyclic_wellFounded cones.elements cones.complete (acyclic_reverse focus)
  intro c
  apply wf.induction c
  intro d ih a
  have first := level_graft_cone_escape data contents d a
  cases target : data.assembly.focus d with
  | none =>
      simpa only [levelGraftFocusTarget, target, Option.map_none, levelGraftRepresentative] using first
  | some e =>
      have next : Reach (levelGraftRelation data) (levelGraftConeVertex d a)
          (levelGraftConeVertex e (data.root e)) := by
        simpa only [levelGraftFocusTarget, target, Option.map_some, levelGraftRepresentative] using first
      exact reach_trans next (ih e target (data.root e))

theorem level_graft_frees_return (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (freeGraph : Acyclic (levelFreeRelation data.assembly)) (ret : Option F)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape) :
    ∀ f, Reach (levelGraftRelation data) (levelGraftFreeVertex f) none := by
  let wf := finite_acyclic_wellFounded frees.elements frees.complete (acyclic_reverse freeGraph)
  intro f
  apply wf.induction f
  intro a ih
  classical
  by_cases own : data.freeEscape a = true
  · exact reach_edge (Or.inr ⟨own, rfl⟩)
  · have outgoing : ∃ node, data.assembly.freeEdges a node := by
      by_cases existsEdge : ∃ node, data.assembly.freeEdges a node
      · exact existsEdge
      · have zero := (level_nonreturn_degree_zero cones frees data.assembly ret a).mpr
          (fun node _ edge => existsEdge ⟨node, edge⟩)
        exact False.elim (own (escapeRule a zero))
    obtain ⟨node, edge⟩ := outgoing
    have first : Reach (levelGraftRelation data) (levelGraftFreeVertex a)
        (levelGraftRepresentative data (some node)) := reach_edge (Or.inl ⟨node, edge, rfl⟩)
    cases node with
    | inl c => exact reach_trans first (level_graft_cones_return cones data contents focus c (data.root c))
    | inr b => exact reach_trans first (ih b edge)

theorem level_graft_strong (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (allowed : C → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly allowed ret) (contents : LevelGraftContentSpec data)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape) :
    Strong (levelGraftRelation data) := by
  have flow := level_graft_flow data contents assembly.2.2.2.2.1
  have toRoot : ∀ a, Reach (levelGraftRelation data) a none := by
    intro a
    cases a with
    | none => exact .refl
    | some a =>
        cases a with
        | inl a => exact level_graft_cones_return cones data contents assembly.1 a.fst a.snd
        | inr f =>
            exact level_graft_frees_return cones frees data contents assembly.1 assembly.2.1
              ret escapeRule f
  intro a b
  exact reach_trans (toRoot a) (flow b)

end ReducibleFlow.Formal


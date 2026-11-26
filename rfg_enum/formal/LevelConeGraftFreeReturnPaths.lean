module
public import LevelConeGraftRestrictedPaths
public import TreeLeafPruning

@[expose] public section

/-! Actual graft paths avoid a physical free return. The original
non-return-degree rule resolves surviving frees without using that return. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_physical_representative_survives (data : LevelConeGraftData C F B)
    (r : F) (node : Sum C F) (physical : LevelPhysicalNode (some r) node) :
    levelGraftRepresentative data (some node) ≠ levelGraftFreeVertex r := by
  cases node with
  | inl c => intro same; cases same
  | inr f =>
      intro same
      have equal : f = r := Sum.inr.inj (Option.some.inj same)
      subst f
      exact physical rfl

theorem level_graft_free_return_fed_path (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (r : F)
    {a b : Option (Sum C F)}
    (path : Reach (deleteVertex (levelFedRelation data.assembly) (some (.inr r))) a b) :
    Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
      (levelGraftRepresentative data a) (levelGraftRepresentative data b) := by
  have lifted := level_graft_fed_path_lift_restricted data contents
    (P := fun node => node ≠ some (.inr r)) path
  exact reach_mono (fun _ _ edge =>
    ⟨fun same => edge.1 ((level_graft_projection_free_iff r _).mpr same),
      fun same => edge.2.1 ((level_graft_projection_free_iff r _).mpr same), edge.2.2⟩) lifted

theorem level_graft_cones_return_without_free (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly)) (r : F) :
    ∀ c, ∀ a : B c,
      Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
        (levelGraftConeVertex c a) none := by
  let wf := finite_acyclic_wellFounded cones.elements cones.complete (acyclic_reverse focus)
  intro c
  apply wf.induction c
  intro d ih a
  have source : (some (.inl d) : Option (Sum C F)) ≠ some (.inr r) := by
    intro same; cases same
  have target : (data.assembly.focus d).map Sum.inl ≠ some (Sum.inr r) := by
    cases data.assembly.focus d <;> intro same <;> cases same
  have restricted := level_graft_cone_escape_restricted data contents d a
    (P := fun node => node ≠ some (.inr r)) source target
  have first : Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
      (levelGraftConeVertex d a) (levelGraftFocusTarget data d) :=
    reach_mono (fun _ _ edge =>
      ⟨fun same => edge.1 ((level_graft_projection_free_iff r _).mpr same),
        fun same => edge.2.1 ((level_graft_projection_free_iff r _).mpr same), edge.2.2⟩) restricted
  cases next : data.assembly.focus d with
  | none =>
      simpa only [levelGraftFocusTarget, next, Option.map_none, levelGraftRepresentative] using first
  | some e =>
      have toNext : Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
          (levelGraftConeVertex d a) (levelGraftConeVertex e (data.root e)) := by
        simpa only [levelGraftFocusTarget, next, Option.map_some, levelGraftRepresentative] using first
      exact reach_trans toNext (ih e next (data.root e))

theorem level_graft_frees_return_without_return (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (freeGraph : Acyclic (levelFreeRelation data.assembly)) (r : F)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly (some r) data.freeEscape) :
    ∀ f, f ≠ r → Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
      (levelGraftFreeVertex f) none := by
  let wf := finite_acyclic_wellFounded frees.elements frees.complete (acyclic_reverse freeGraph)
  intro f
  apply wf.induction f
  intro a ih surviving
  have sourceNe : (levelGraftFreeVertex a : LevelConeGraftVertex C F B) ≠ levelGraftFreeVertex r :=
    fun same => surviving (Sum.inr.inj (Option.some.inj same))
  have rootNe : (none : LevelConeGraftVertex C F B) ≠ levelGraftFreeVertex r := by
    intro same; cases same
  classical
  by_cases own : data.freeEscape a = true
  · exact reach_edge ⟨sourceNe, rootNe, Or.inr ⟨own, rfl⟩⟩
  · have outgoing : ∃ node, LevelPhysicalNode (some r) node ∧ data.assembly.freeEdges a node := by
      by_cases existsEdge : ∃ node, LevelPhysicalNode (some r) node ∧ data.assembly.freeEdges a node
      · exact existsEdge
      · have zero := (level_nonreturn_degree_zero cones frees data.assembly (some r) a).mpr
          (fun node physical edge => existsEdge ⟨node, physical, edge⟩)
        exact False.elim (own (escapeRule a zero))
    obtain ⟨node, physical, edge⟩ := outgoing
    have first : Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
        (levelGraftFreeVertex a) (levelGraftRepresentative data (some node)) :=
      reach_edge ⟨sourceNe, level_graft_physical_representative_survives data r node physical,
        Or.inl ⟨node, edge, rfl⟩⟩
    cases node with
    | inl c =>
        exact reach_trans first (level_graft_cones_return_without_free cones data contents focus r c (data.root c))
    | inr b =>
        have retained : b ≠ r := by
          intro same
          subst b
          exact physical rfl
        exact reach_trans first (ih b edge retained)

end ReducibleFlow.Formal


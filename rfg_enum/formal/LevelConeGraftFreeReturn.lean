module
public import LevelConeGraftFreeReturnPaths

@[expose] public section

/-! A physical free return has exactly its entry edge, and deleting it
leaves a genuinely strong graph on the surviving-label subtype. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_free_return_only_entry (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (allowed : C → Prop) (r : F)
    (assembly : LevelAssemblySpec data.assembly allowed (some r))
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly (some r) data.freeEscape)
    (b : LevelConeGraftVertex C F B) :
    levelGraftRelation data (levelGraftFreeVertex r) b ↔ b = none := by
  have noMatrix := assembly.2.2.1 r rfl
  have zero := (level_nonreturn_degree_zero cones frees data.assembly (some r) r).mpr
    (fun node _ => noMatrix node)
  have own := escapeRule r zero
  constructor
  · rintro (⟨node, edge, _⟩ | ⟨_, same⟩)
    · exact False.elim (noMatrix node edge)
    · exact same
  · intro same
    exact Or.inr ⟨own, same⟩

theorem level_graft_free_return_fed_flow (data : LevelConeGraftData C F B)
    (allowed : C → Prop) (r : F) (assembly : LevelAssemblySpec data.assembly allowed (some r)) :
    ∀ node, node ≠ some (.inr r) →
      Reach (deleteVertex (levelFedRelation data.assembly) (some (.inr r))) none node := by
  have sink : ∀ node, ¬ levelFedRelation data.assembly (some (.inr r)) node := by
    intro node
    cases node with
    | none => exact fun impossible => impossible
    | some node => exact assembly.2.2.1 r rfl node
  intro node surviving
  exact reach_delete_sink sink (by intro same; cases same) surviving (assembly.2.2.2.2.1 node)

theorem level_graft_free_return_surviving_flow (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (allowed : C → Prop) (r : F)
    (assembly : LevelAssemblySpec data.assembly allowed (some r)) :
    ∀ a, a ≠ levelGraftFreeVertex r →
      Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r)) none a := by
  intro a surviving
  cases a with
  | none => exact .refl
  | some a =>
      cases a with
      | inr f =>
          have different : (some (.inr f) : Option (Sum C F)) ≠ some (.inr r) := by
            intro same
            have equal := Sum.inr.inj (Option.some.inj same)
            exact surviving (congrArg levelGraftFreeVertex equal)
          exact level_graft_free_return_fed_path data contents r
            (level_graft_free_return_fed_flow data allowed r assembly (some (.inr f)) different)
      | inl a =>
          obtain ⟨c, v⟩ := a
          have entry := level_graft_free_return_fed_path data contents r
            (level_graft_free_return_fed_flow data allowed r assembly (some (.inl c))
              (by intro same; cases same))
          have internal : Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r))
              (levelGraftConeVertex c (data.root c)) (levelGraftConeVertex c v) := by
            apply reach_mono ?_ (level_graft_cone_flow data c (contents c).1 v)
            intro p q edge
            refine ⟨?_, ?_, edge.2.2⟩
            · intro same
              rw [same] at edge
              cases edge.1
            · intro same
              rw [same] at edge
              cases edge.2.1
          exact reach_trans entry internal

theorem level_graft_free_return_old_strong (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (allowed : C → Prop) (r : F) (assembly : LevelAssemblySpec data.assembly allowed (some r))
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly (some r) data.freeEscape) :
    Strong (inducedRelation (levelGraftRelation data) (fun v => v ≠ levelGraftFreeVertex r)) := by
  have toEntry : ∀ a, a ≠ levelGraftFreeVertex r →
      Reach (deleteVertex (levelGraftRelation data) (levelGraftFreeVertex r)) a none := by
    intro a surviving
    cases a with
    | none => exact .refl
    | some a =>
        cases a with
        | inl a =>
            exact level_graft_cones_return_without_free cones data contents assembly.1 r a.fst a.snd
        | inr f =>
            have different : f ≠ r := fun same => surviving (congrArg levelGraftFreeVertex same)
            exact level_graft_frees_return_without_return cones frees data contents assembly.1 assembly.2.1
              r escapeRule f different
  intro a b
  apply (reach_induced_iff a b).mpr
  exact reach_trans (toEntry a.val a.property)
    (level_graft_free_return_surviving_flow data contents allowed r assembly b.val b.property)

end ReducibleFlow.Formal


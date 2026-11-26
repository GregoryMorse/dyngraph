module
public import LevelConeGraftGeometry

@[expose] public section

/-! The graft projects onto the original assembly DAG. Inside a cone
fiber it retains only recursive content edges with non-entry targets. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_projection_none_iff (a : LevelConeGraftVertex C F B) :
    levelGraftProjection a = none ↔ a = none := by
  cases a with
  | none => simp [levelGraftProjection]
  | some a => cases a <;> simp [levelGraftProjection]

theorem level_graft_projection_free_iff (f : F) (a : LevelConeGraftVertex C F B) :
    levelGraftProjection a = some (.inr f) ↔ a = levelGraftFreeVertex f := by
  cases a with
  | none => simp [levelGraftProjection, levelGraftFreeVertex]
  | some a => cases a <;> simp [levelGraftProjection, levelGraftFreeVertex]

theorem level_graft_representative_nonroot (data : LevelConeGraftData C F B) (node : Sum C F) :
    levelGraftRepresentative data (some node) ≠ none := by
  cases node <;> simp [levelGraftRepresentative, levelGraftConeVertex, levelGraftFreeVertex]

theorem level_graft_projection_edge (data : LevelConeGraftData C F B)
    {a b : LevelConeGraftVertex C F B} (edge : levelGraftRelation data a b) (nonroot : b ≠ none) :
    levelGraftProjection a = levelGraftProjection b ∨
      levelFedRelation data.assembly (levelGraftProjection a) (levelGraftProjection b) := by
  cases a with
  | none =>
      obtain ⟨node, direct, same⟩ := edge
      subst b
      right
      rw [level_graft_projection_representative]
      exact direct
  | some a =>
      cases a with
      | inl a =>
          obtain ⟨c, v⟩ := a
          rcases edge with ⟨target, _, _, same⟩ | ⟨_, same⟩
          · subst b
            exact Or.inl rfl
          · subst b
            rw [level_graft_projection_focus]
            cases focus : data.assembly.focus c with
            | none =>
                have root : levelGraftFocusTarget data c = none := by
                  simp only [levelGraftFocusTarget, focus, Option.map_none, levelGraftRepresentative]
                exact False.elim (nonroot root)
            | some d =>
                right
                change data.assembly.focus c = some d
                exact focus
      | inr f =>
          rcases edge with ⟨node, free, same⟩ | ⟨_, same⟩
          · subst b
            right
            rw [level_graft_projection_representative]
            exact free
          · exact False.elim (nonroot same)

theorem level_graft_fiber_internal_edge (data : LevelConeGraftData C F B)
    (acyclic : Acyclic (levelFocusRelation data.assembly)) (c : C)
    {a b : LevelConeGraftVertex C F B} (atA : LevelGraftFiber c a) (atB : LevelGraftFiber c b)
    (edge : levelGraftRelation data a b) :
    levelGraftFiberRead data c b ≠ data.root c ∧
      data.content c (levelGraftFiberRead data c a) (levelGraftFiberRead data c b) := by
  apply (level_graft_internal_edge_iff data acyclic c _ _).mp
  rw [level_graft_fiber_read_spec data c a atA, level_graft_fiber_read_spec data c b atB]
  exact edge

end ReducibleFlow.Formal


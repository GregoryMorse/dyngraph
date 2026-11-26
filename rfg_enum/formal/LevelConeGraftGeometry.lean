module
public import LevelConeGraft

@[expose] public section

/-! The prescribed disjoint fibers have a derived single entry and escape
target in the independent graft. Domination is not an input certificate. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_fiber_iff (c : C) (a : LevelConeGraftVertex C F B) :
    LevelGraftFiber c a ↔ ∃ b : B c, a = levelGraftConeVertex c b := by
  constructor
  · intro member
    cases a with
    | none => cases member
    | some a =>
        cases a with
        | inr f => cases member
        | inl a =>
            obtain ⟨d, b⟩ := a
            have same : d = c := Sum.inl.inj (Option.some.inj member)
            subst d
            exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    rfl

theorem level_graft_focus_outside_fiber (data : LevelConeGraftData C F B)
    (acyclic : Acyclic (levelFocusRelation data.assembly)) (c : C) :
    ¬ LevelGraftFiber c (levelGraftFocusTarget data c) := by
  intro member
  change levelGraftProjection (levelGraftFocusTarget data c) = some (.inl c) at member
  rw [level_graft_projection_focus] at member
  cases focus : data.assembly.focus c with
  | none => simp only [focus, Option.map_none, reduceCtorEq] at member
  | some d =>
      rw [focus] at member
      have same : d = c := Sum.inl.inj (Option.some.inj member)
      subst d
      exact acyclic c c focus .refl

theorem level_graft_fiber_representative (data : LevelConeGraftData C F B) (c : C)
    (node : Option (Sum C F)) (member : LevelGraftFiber c (levelGraftRepresentative data node)) :
    levelGraftRepresentative data node = levelGraftConeVertex c (data.root c) := by
  have same : node = some (.inl c) :=
    (level_graft_projection_representative data node).symm.trans member
  rw [same]
  rfl

theorem level_graft_internal_edge_iff (data : LevelConeGraftData C F B)
    (acyclic : Acyclic (levelFocusRelation data.assembly)) (c : C) (a b : B c) :
    levelGraftRelation data (levelGraftConeVertex c a) (levelGraftConeVertex c b) ↔
      b ≠ data.root c ∧ data.content c a b := by
  constructor
  · rintro (⟨target, nonroot, edge, same⟩ | ⟨_, same⟩)
    · have equal := level_graft_cone_vertex_injective c b target same
      subst target
      exact ⟨nonroot, edge⟩
    · apply False.elim
      apply level_graft_focus_outside_fiber data acyclic c
      rw [← same]
      rfl
  · intro edge
    exact Or.inl ⟨b, edge.1, edge.2, rfl⟩

theorem level_graft_fiber_entry (data : LevelConeGraftData C F B) (c : C)
    {a b : LevelConeGraftVertex C F B} (outside : ¬ LevelGraftFiber c a)
    (member : LevelGraftFiber c b) (edge : levelGraftRelation data a b) :
    b = levelGraftConeVertex c (data.root c) := by
  cases a with
  | none =>
      obtain ⟨node, _, same⟩ := edge
      rw [same]
      exact level_graft_fiber_representative data c (some node) (same ▸ member)
  | some a =>
      cases a with
      | inl a =>
          obtain ⟨d, v⟩ := a
          rcases edge with ⟨target, _, _, same⟩ | ⟨_, same⟩
          · have equal : d = c := by
              have atTarget : LevelGraftFiber c (levelGraftConeVertex (F := F) d target) := by
                rw [← same]
                exact member
              have label : some (Sum.inl d) = (some (.inl c) : Option (Sum C F)) :=
                atTarget
              exact Sum.inl.inj (Option.some.inj label)
            subst d
            exact False.elim (outside rfl)
          · rw [same]
            apply level_graft_fiber_representative data c _
            change LevelGraftFiber c (levelGraftFocusTarget data d)
            rw [← same]
            exact member
      | inr f =>
          rcases edge with ⟨node, _, same⟩ | ⟨_, same⟩
          · rw [same]
            exact level_graft_fiber_representative data c (some node) (same ▸ member)
          · subst b
            cases member

theorem level_graft_fiber_exit (data : LevelConeGraftData C F B) (c : C)
    {a b : LevelConeGraftVertex C F B} (member : LevelGraftFiber c a)
    (outside : ¬ LevelGraftFiber c b) (edge : levelGraftRelation data a b) :
    b = levelGraftFocusTarget data c := by
  obtain ⟨v, same⟩ := (level_graft_fiber_iff c a).mp member
  subst a
  rcases edge with ⟨target, _, _, same⟩ | ⟨_, same⟩
  · exact False.elim (outside (same ▸ (show LevelGraftFiber c (levelGraftConeVertex c target) from rfl)))
  · exact same

noncomputable def levelGraftFiberRead (data : LevelConeGraftData C F B) (c : C)
    (a : LevelConeGraftVertex C F B) : B c := by
  classical
  exact if witness : ∃ b : B c, a = levelGraftConeVertex c b then Classical.choose witness
    else data.root c

theorem level_graft_fiber_read_spec (data : LevelConeGraftData C F B) (c : C)
    (a : LevelConeGraftVertex C F B) (member : LevelGraftFiber c a) :
    levelGraftConeVertex c (levelGraftFiberRead data c a) = a := by
  classical
  have witness := (level_graft_fiber_iff c a).mp member
  rw [levelGraftFiberRead, dite_eq_left witness]
  exact (Classical.choose_spec witness).symm

theorem level_graft_fiber_read_cone (data : LevelConeGraftData C F B) (c : C) (a : B c) :
    levelGraftFiberRead data c (levelGraftConeVertex c a) = a := by
  exact level_graft_cone_vertex_injective c _ _
    (level_graft_fiber_read_spec data c _ rfl)

end ReducibleFlow.Formal


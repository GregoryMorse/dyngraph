module
public import LevelConeGraftProjection

@[expose] public section

/-! Acyclicity of the independent graft below the level entry follows
from the assembly DAG and the actual recursive content graphs. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

def levelGraftInnerRelation (data : LevelConeGraftData C F B) (c : C) (a b : B c) : Prop :=
  b ≠ data.root c ∧ data.content c a b

theorem level_graft_inner_acyclic (data : LevelConeGraftData C F B) (c : C)
    (flat : Acyclic (deleteVertex (data.content c) (data.root c))) :
    Acyclic (levelGraftInnerRelation data c) := by
  apply acyclic_add_source
  · intro a edge
    exact edge.1 rfl
  · intro a b edge back
    have includeEdges : ∀ p q, deleteVertex (levelGraftInnerRelation data c) (data.root c) p q →
        deleteVertex (data.content c) (data.root c) p q :=
      fun _ _ step => ⟨step.1, step.2.1, step.2.2.2⟩
    exact flat a b (includeEdges a b edge) (reach_mono includeEdges back)

theorem level_graft_cone_fiber_acyclic (data : LevelConeGraftData C F B)
    (focus : Acyclic (levelFocusRelation data.assembly)) (c : C)
    (flat : Acyclic (deleteVertex (data.content c) (data.root c))) :
    Acyclic (inside (levelGraftRelation data) (LevelGraftFiber c)) := by
  have mapping : ∀ a b, inside (levelGraftRelation data) (LevelGraftFiber c) a b →
      levelGraftInnerRelation data c (levelGraftFiberRead data c a) (levelGraftFiberRead data c b) :=
    fun _ _ edge => level_graft_fiber_internal_edge data focus c edge.1 edge.2.1 edge.2.2
  intro a b edge back
  exact level_graft_inner_acyclic data c flat _ _ (mapping a b edge)
    (reach_map (levelGraftFiberRead data c) mapping back)

theorem level_graft_root_no_loop (data : LevelConeGraftData C F B) :
    ¬ levelGraftRelation data none none := by
  rintro ⟨node, _, same⟩
  exact level_graft_representative_nonroot data node same.symm

theorem level_graft_free_fiber_acyclic (data : LevelConeGraftData C F B)
    (freeGraph : Acyclic (levelFreeRelation data.assembly)) (f : F) :
    Acyclic (inside (levelGraftRelation data) (fun a => levelGraftProjection a = some (.inr f))) := by
  intro a b edge _
  have atA := (level_graft_projection_free_iff f a).mp edge.1
  have atB := (level_graft_projection_free_iff f b).mp edge.2.1
  subst a
  subst b
  rcases edge.2.2 with ⟨node, arc, same⟩ | ⟨_, same⟩
  · have label := congrArg levelGraftProjection same
    rw [level_graft_projection_representative] at label
    have target : node = .inr f := (Option.some.inj label).symm
    subst node
    exact freeGraph f f arc .refl
  · cases same

theorem level_graft_flat (data : LevelConeGraftData C F B)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (freeGraph : Acyclic (levelFreeRelation data.assembly))
    (contents : ∀ c, Acyclic (deleteVertex (data.content c) (data.root c))) :
    Acyclic (deleteVertex (levelGraftRelation data) none) := by
  have fibers : ∀ node, Acyclic (inside (levelGraftRelation data)
      (fun a => levelGraftProjection a = node)) := by
    intro node
    cases node with
    | none =>
        intro a b edge _
        have atA := (level_graft_projection_none_iff a).mp edge.1
        have atB := (level_graft_projection_none_iff b).mp edge.2.1
        subst a
        subst b
        exact level_graft_root_no_loop data edge.2.2
    | some node =>
        cases node with
        | inl c => exact level_graft_cone_fiber_acyclic data focus c (contents c)
        | inr f => exact level_graft_free_fiber_acyclic data freeGraph f
  apply acyclic_of_acyclic_fibers levelGraftProjection (level_fed_acyclic focus freeGraph)
    (fun _ _ edge => level_graft_projection_edge data edge.2.2 edge.2.1)
  intro node a b edge back
  have includeEdges : ∀ p q,
      inside (deleteVertex (levelGraftRelation data) none) (fun a => levelGraftProjection a = node) p q →
      inside (levelGraftRelation data) (fun a => levelGraftProjection a = node) p q :=
    fun _ _ step => ⟨step.1, step.2.1, step.2.2.2.2⟩
  exact fibers node a b (includeEdges a b edge) (reach_mono includeEdges back)

theorem level_graft_loopless (data : LevelConeGraftData C F B)
    (flat : Acyclic (deleteVertex (levelGraftRelation data) none)) :
    ∀ a, ¬ levelGraftRelation data a a := by
  intro a edge
  classical
  by_cases root : a = none
  · subst a
    exact level_graft_root_no_loop data edge
  · exact flat a a ⟨root, root, edge⟩ .refl

theorem level_graft_fiber_dominates (data : LevelConeGraftData C F B) (c : C)
    {a : LevelConeGraftVertex C F B} (member : LevelGraftFiber c a) :
    Dominates (levelGraftRelation data) none (levelGraftConeVertex c (data.root c)) a :=
  common_entry_dominates (fun _ _ outside inside edge => level_graft_fiber_entry data c outside inside edge)
    (fun impossible => by cases impossible) member

end ReducibleFlow.Formal


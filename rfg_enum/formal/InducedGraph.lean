module
public import StructuralTheorems

@[expose] public section

/-! Induced regions as actual vertex types.  Restricting only the edge
relation on an ambient type leaves artificial isolated vertices; counting
and standalone T1/T2 collapse instead use the subtype of region vertices. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

theorem reach_subtype_lift {E : V → V → Prop} {S : V → Prop} {a b : V}
    (ha : S a) (hb : S b) (path : Reach (inside E S) a b) :
    Reach (inducedRelation E S) ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih => exact .tail (ih edge.1) edge.2.2

theorem reach_induced_iff {E : V → V → Prop} {S : V → Prop}
    (a b : {v : V // S v}) :
    Reach (inducedRelation E S) a b ↔ Reach (inside E S) a.val b.val := by
  constructor
  · exact reach_map Subtype.val (fun u v edge => ⟨u.property, v.property, edge⟩)
  · exact reach_subtype_lift a.property b.property

theorem deleted_reach_induced_iff {E : V → V → Prop} {S : V → Prop}
    (x a b : {v : V // S v}) :
    Reach (deleteVertex (inducedRelation E S) x) a b ↔
      Reach (deleteVertex (inside E S) x.val) a.val b.val := by
  constructor
  · apply reach_map Subtype.val
    intro u v edge
    have ux : u.val ≠ x.val := fun eq => edge.1 (Subtype.ext eq)
    have vx : v.val ≠ x.val := fun eq => edge.2.1 (Subtype.ext eq)
    exact ⟨ux, vx, u.property, v.property, edge.2.2⟩
  · intro path
    have confined : Reach (inside (deleteVertex E x.val) S) a.val b.val :=
      reach_mono (fun _ _ edge =>
        ⟨edge.2.2.1, edge.2.2.2.1, edge.1, edge.2.1, edge.2.2.2.2⟩) path
    have lifted := reach_subtype_lift a.property b.property confined
    apply reach_mono (h := lifted)
    intro u v edge
    exact ⟨fun eq => edge.1 (congrArg Subtype.val eq),
      fun eq => edge.2.1 (congrArg Subtype.val eq), edge.2.2⟩

theorem dominates_induced_iff {E : V → V → Prop} {S : V → Prop}
    (root x target : {v : V // S v}) :
    Dominates (inducedRelation E S) root x target ↔
      Dominates (inside E S) root.val x.val target.val := by
  constructor
  · intro dom
    rcases dom with eq | eq | avoids
    · exact Or.inl (congrArg Subtype.val eq)
    · exact Or.inr (Or.inl (congrArg Subtype.val eq))
    · exact Or.inr (Or.inr (fun path =>
        avoids ((deleted_reach_induced_iff x root target).mpr path)))
  · intro dom
    rcases dom with eq | eq | avoids
    · exact Or.inl (Subtype.ext eq)
    · exact Or.inr (Or.inl (Subtype.ext eq))
    · exact Or.inr (Or.inr (fun path =>
        avoids ((deleted_reach_induced_iff x root target).mp path)))

theorem hu_induced {E : V → V → Prop} {S : V → Prop} (root : {v : V // S v})
    (hu : HUreducible (inside E S) root.val) : HUreducible (inducedRelation E S) root := by
  obtain ⟨F, subset, acyclic, back⟩ := hu
  refine ⟨fun a b => F a.val b.val, ?_, ?_, ?_⟩
  · intro a b edge
    exact (subset a.val b.val edge).2.2
  · intro a b edge path
    exact (acyclic a.val b.val edge) (reach_map Subtype.val (fun _ _ e => e) path)
  · intro a b edge missing
    apply (dominates_induced_iff root b a).mpr
    exact back a.val b.val ⟨a.property, b.property, edge⟩ missing

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by
  classical
  intro w
  unfold subtypeVertices
  apply List.mem_filterMap.mpr
  exact ⟨w.val, cover w.val w.property, by simp [w.property]⟩

/-- Standalone reducibility means collapse on the region's actual vertex
set, not collapse of an ambient relation with isolated outside vertices. -/
theorem region_standalone_collapse {E : V → V → Prop} {S : V → Prop}
    (vertices : List V) (cover : ∀ v, S v → v ∈ vertices)
    (root : {v : V // S v}) (flow : FlowOn E S root.val)
    (hu : HUreducible (inside E S) root.val) : T1T2Collapse (inducedRelation E S) root := by
  have localFlow : Flow (inducedRelation E S) root := fun target =>
    (reach_induced_iff root target).mpr (flow target.val target.property)
  exact (finite_collapse_iff_hu (subtypeVertices S vertices)
    (subtypeVertices_complete vertices cover) localFlow).mpr (hu_induced root hu)

theorem reach_subtype_relation {S : V → Prop}
    {F : {v : V // S v} → {v : V // S v} → Prop} {a b : V}
    (ha : S a) (hb : S b)
    (path : Reach (fun u v => ∃ (hu : S u) (hv : S v), F ⟨u, hu⟩ ⟨v, hv⟩) a b) :
    Reach F ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction path with
  | refl => exact .refl
  | tail _ edge ih =>
      obtain ⟨hu, hv, localEdge⟩ := edge
      exact .tail (ih hu) localEdge

/-- Conversely, the subtype characterization lifts without imposing any
reachability condition on isolated vertices outside the induced set. -/
theorem hu_from_induced {E : V → V → Prop} {S : V → Prop}
    (root : {v : V // S v}) (hu : HUreducible (inducedRelation E S) root) :
    HUreducible (inside E S) root.val := by
  obtain ⟨F, included, acyclic, back⟩ := hu
  let A : V → V → Prop := fun u v =>
    ∃ (hu : S u) (hv : S v), F ⟨u, hu⟩ ⟨v, hv⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro u v edge
    obtain ⟨hu, hv, localEdge⟩ := edge
    exact ⟨hu, hv, included _ _ localEdge⟩
  · intro u v edge returnPath
    obtain ⟨hu, hv, localEdge⟩ := edge
    exact acyclic _ _ localEdge (reach_subtype_relation hv hu returnPath)
  · intro u v edge missing
    have localMissing : ¬ F ⟨u, edge.1⟩ ⟨v, edge.2.1⟩ :=
      fun f => missing ⟨edge.1, edge.2.1, f⟩
    exact (dominates_induced_iff root ⟨v, edge.2.1⟩ ⟨u, edge.1⟩).mp
      (back _ _ edge.2.2 localMissing)

theorem hu_induced_iff {E : V → V → Prop} {S : V → Prop}
    (root : {v : V // S v}) :
    HUreducible (inducedRelation E S) root ↔ HUreducible (inside E S) root.val :=
  ⟨hu_from_induced root, hu_induced root⟩

end ReducibleFlow.Formal


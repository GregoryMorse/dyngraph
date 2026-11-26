module
public import GeneralEntryExitReachableJoin

@[expose] public section

/-! Extract the actual internal entry/exit graph and the whole external
lambda configuration. Paths to the exit must first enter the selected set. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem reach_first_selected_edge {E : V → V → Prop} {selected : V → Prop}
    {start last : V} (outside : ¬ selected start) (inside : selected last) (path : Reach E start last) :
    ∃ a : {v : V // ¬ selected v}, ∃ b : {v : V // selected v},
      Reach (inducedRelation E (fun v => ¬ selected v)) ⟨start, outside⟩ a ∧ E a.val b.val := by
  classical
  have split : ∀ {target}, Reach E start target →
      (∃ a : {v : V // ¬ selected v}, a.val = target ∧
        Reach (inducedRelation E (fun v => ¬ selected v)) ⟨start, outside⟩ a) ∨
      (∃ a : {v : V // ¬ selected v}, ∃ b : {v : V // selected v},
        Reach (inducedRelation E (fun v => ¬ selected v)) ⟨start, outside⟩ a ∧ E a.val b.val) := by
    intro target walk
    induction walk with
    | refl => exact Or.inl ⟨⟨start, outside⟩, rfl, Reach.refl⟩
    | @tail previous target before edge ih =>
      rcases ih with ⟨a, same, path⟩ | crossing
      · by_cases hit : selected target
        · exact Or.inr ⟨a, ⟨target, hit⟩, path, same.symm ▸ edge⟩
        · exact Or.inl ⟨⟨target, hit⟩, rfl, Reach.tail path (show E a.val target from same.symm ▸ edge)⟩
      · exact Or.inr crossing
  rcases split path with ⟨a, same, _⟩ | crossing
  · exact False.elim (a.property (same.symm ▸ inside))
  · exact crossing

def generalEntryExitReachableSplit {h t : V} {selected : V → Prop}
    (entrySelected : selected h) (exitSelected : selected t)
    (graph : GeneralEntryExitReachableFiber h t selected) :
    GeneralEntryExitReachableData h t selected entrySelected exitSelected := by
  let original : GeneralRootReachableFiber h selected := ⟨graph.val.val, graph.val.property.1, graph.property⟩
  let rootData := generalRootReachableSplit entrySelected original
  have internalCo : ∀ v : {v : V // selected v},
      Reach (inducedRelation graph.val.val selected) v ⟨t, exitSelected⟩ := by
    intro v
    have lift : ∀ {last}, Reach graph.val.val v.val last → ∀ inside : selected last,
        Reach (inducedRelation graph.val.val selected) v ⟨last, inside⟩ := by
      intro last path
      induction path with
      | refl => intro inside; exact Reach.refl
      | @tail previous last before edge ih =>
        intro inside
        have previousInside := (graph.property previous).mp
          (reach_trans ((graph.property v.val).mpr v.property) before)
        exact Reach.tail (ih previousInside) edge
    exact lift (graph.val.property.2 v.val) exitSelected
  have outsideCo : ∀ v : {v : V // ¬ selected v},
      ∃ last : {v : V // ¬ selected v}, ∃ pool : {v : V // selected v},
        Reach (inducedRelation graph.val.val (fun v => ¬ selected v)) v last ∧ graph.val.val last.val pool.val := by
    intro v
    exact reach_first_selected_edge v.property exitSelected (graph.val.property.2 v.val)
  exact (⟨rootData.fst.val, rootData.fst.property.1, rootData.fst.property.2, internalCo⟩,
    ⟨(⟨inducedRelation graph.val.val (fun v => ¬ selected v), fun v => graph.val.property.1 v.val⟩,
      fun v pool => graph.val.val v.val pool.val), outsideCo⟩)

end ReducibleFlow.Formal


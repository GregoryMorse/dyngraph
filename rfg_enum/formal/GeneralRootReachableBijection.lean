module
public import GeneralRootReachableEdges

@[expose] public section

/-! Both inverse maps for the actual root-reachable-set decomposition.
Internal graphs are unrestricted root-reachable digraphs, with no HU condition. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def GeneralRootReachableFiber (h : V) (selected : V → Prop) :=
  {E : V → V → Prop // Loopless E ∧ ∀ v, Reach E h v ↔ selected v}

abbrev GeneralRootReachableData (h : V) (selected : V → Prop) (rootSelected : selected h) :=
  GeneralRootedCfg {v : V // selected v} ⟨h, rootSelected⟩ × (GeneralRootFreeEdge selected → Prop)

noncomputable def generalRootReachableJoinEdges {h : V} {selected : V → Prop} {rootSelected : selected h}
    (data : GeneralRootReachableData h selected rootSelected) (a b : V) : Prop := by
  classical
  exact if inFirst : selected a then
    if inLast : selected b then data.fst.val ⟨a, inFirst⟩ ⟨b, inLast⟩ else False
  else if different : a ≠ b then data.snd ⟨(a, b), inFirst, different⟩ else False

theorem general_root_reachable_join_loopless {h : V} {selected : V → Prop} {rootSelected : selected h}
    (data : GeneralRootReachableData h selected rootSelected) : Loopless (generalRootReachableJoinEdges data) := by
  classical
  intro v
  unfold generalRootReachableJoinEdges
  by_cases inside : selected v
  · rw [dite_eq_left inside, dite_eq_left inside]
    exact data.fst.property.1 ⟨v, inside⟩
  · rw [dite_eq_right inside, dite_eq_right (fun different => different rfl)]
    exact False.elim

theorem general_root_reachable_join_exact {h : V} {selected : V → Prop} {rootSelected : selected h}
    (data : GeneralRootReachableData h selected rootSelected) (v : V) :
    Reach (generalRootReachableJoinEdges data) h v ↔ selected v := by
  classical
  have closed : ∀ a b, generalRootReachableJoinEdges data a b → selected a → selected b := by
    intro a b edge inFirst
    unfold generalRootReachableJoinEdges at edge
    rw [dite_eq_left inFirst] at edge
    by_cases inLast : selected b
    · exact inLast
    · rw [dite_eq_right inLast] at edge
      exact False.elim edge
  constructor
  · intro path
    induction path with
    | refl => exact rootSelected
    | tail _ edge ih => exact closed _ _ edge ih
  · intro inside
    exact reach_map Subtype.val (fun first last edge => by
      unfold generalRootReachableJoinEdges
      rw [dite_eq_left first.property, dite_eq_left last.property]
      exact edge) (data.fst.property.2 ⟨v, inside⟩)

noncomputable def generalRootReachableJoin {h : V} {selected : V → Prop} {rootSelected : selected h}
    (data : GeneralRootReachableData h selected rootSelected) : GeneralRootReachableFiber h selected :=
  ⟨generalRootReachableJoinEdges data, general_root_reachable_join_loopless data, general_root_reachable_join_exact data⟩

def generalRootReachableSplit {h : V} {selected : V → Prop} (rootSelected : selected h)
    (graph : GeneralRootReachableFiber h selected) : GeneralRootReachableData h selected rootSelected := by
  have internalFlow : Flow (inducedRelation graph.val selected) (⟨h, rootSelected⟩ : {v : V // selected v}) := by
    have lift : ∀ {v : V}, Reach graph.val h v → ∀ inside : selected v,
        Reach (inducedRelation graph.val selected) ⟨h, rootSelected⟩ ⟨v, inside⟩ := by
      intro v path
      induction path with
      | refl => intro inside; exact Reach.refl
      | @tail previous last path edge ih =>
        intro inside
        exact Reach.tail (ih ((graph.property.2 previous).mp path)) edge
    intro v
    exact lift ((graph.property.2 v.val).mpr v.property) v.property
  exact (⟨inducedRelation graph.val selected, fun v => graph.property.1 v.val, internalFlow⟩,
    fun pair => graph.val pair.val.fst pair.val.snd)

theorem general_root_reachable_join_split {h : V} {selected : V → Prop} (rootSelected : selected h)
    (graph : GeneralRootReachableFiber h selected) :
    generalRootReachableJoin (generalRootReachableSplit rootSelected graph) = graph := by
  classical
  apply Subtype.ext
  funext a b
  change (if inFirst : selected a then
    if inLast : selected b then graph.val a b else False
    else if different : a ≠ b then graph.val a b else False) = graph.val a b
  by_cases inFirst : selected a
  · rw [dite_eq_left inFirst]
    by_cases inLast : selected b
    · rw [dite_eq_left inLast]
    · rw [dite_eq_right inLast]
      apply propext
      exact ⟨False.elim, fun edge => inLast ((graph.property.2 b).mp
        (Reach.tail ((graph.property.2 a).mpr inFirst) edge))⟩
  · rw [dite_eq_right inFirst]
    by_cases different : a ≠ b
    · rw [dite_eq_left different]
    · rw [dite_eq_right different]
      apply propext
      exact ⟨False.elim, fun edge => graph.property.1 a ((Classical.byContradiction different).symm ▸ edge)⟩

theorem general_root_reachable_split_join {h : V} {selected : V → Prop} {rootSelected : selected h}
    (data : GeneralRootReachableData h selected rootSelected) :
    generalRootReachableSplit rootSelected (generalRootReachableJoin data) = data := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    funext a b
    change generalRootReachableJoinEdges data a.val b.val = data.fst.val a b
    unfold generalRootReachableJoinEdges
    rw [dite_eq_left a.property, dite_eq_left b.property]
  · funext pair
    change generalRootReachableJoinEdges data pair.val.fst pair.val.snd = data.snd pair
    unfold generalRootReachableJoinEdges
    rw [dite_eq_right pair.property.1, dite_eq_left pair.property.2]
    cases pair with
    | mk pair valid => cases pair; rfl

end ReducibleFlow.Formal


module

public import LNF.Jungle

public section

/-! Forward-edge path substitution.  These are semantic components of the
forward-update theorems; their connection to collapse, types, and rejection
is proved in Reducible.ForwardUpdate. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem localBody_insert_shortcut {E : V → V → Prop} {P : V → Prop}
    {x y h w : V} (replacement : Reach (inside E P) x y) :
    LocalBody (insertEdge E x y) P h w ↔ LocalBody E P h w := by
  constructor
  · intro member
    refine ⟨member.1, reach_simulate ?_ member.2⟩
    intro a b edge
    rcases edge with ⟨pa, pb, old | ⟨rfl, rfl⟩⟩
    · exact reach_edge ⟨pa, pb, old⟩
    · exact replacement
  · exact localBody_mono (fun _ _ edge => Or.inl edge)

theorem localBody_remove_shortcut {E : V → V → Prop} {P : V → Prop}
    {x y h w : V} (replacement : Reach (inside (removeEdge E x y) P) x y) :
    LocalBody (removeEdge E x y) P h w ↔ LocalBody E P h w := by
  constructor
  · exact localBody_mono (fun _ _ edge => edge.1)
  · intro member
    refine ⟨member.1, reach_simulate ?_ member.2⟩
    intro a b edge
    by_cases same : a = x ∧ b = y
    · rcases same with ⟨rfl, rfl⟩
      exact replacement
    · exact reach_edge ⟨edge.1, edge.2.1, edge.2.2, same⟩

theorem forward_insert_localBody (C : Configuration V) {h x y w : V}
    (hx : C.jungle.Anc h x) (xy : C.jungle.Anc x y) :
    LocalBody (insertEdge C.edge x y) (C.jungle.Anc h) h w ↔
      LocalBody C.edge (C.jungle.Anc h) h w :=
  localBody_insert_shortcut (tree_path_inside C hx xy)

/-- The non-tree condition makes every edge of the tree path survive removal. -/
theorem forward_remove_localBody (C : Configuration V) {h x y w : V}
    (hx : C.jungle.Anc h x) (xy : C.jungle.Anc x y)
    (notTree : ¬ C.jungle.realTreeEdge x y) :
    LocalBody (removeEdge C.edge x y) (C.jungle.Anc h) h w ↔
      LocalBody C.edge (C.jungle.Anc h) h w := by
  apply localBody_remove_shortcut
  have treeInside : Reach (inside C.jungle.realTreeEdge (C.jungle.Anc h)) x y := by
    clear notTree
    induction xy with
    | refl => exact Reach.refl
    | @tail a b history edge ih =>
      have ha : C.jungle.Anc h a := reach_trans hx history
      exact Reach.tail ih ⟨ha, Reach.tail ha edge, edge⟩
  apply reach_mono _ treeInside
  intro a b edge
  refine ⟨edge.1, edge.2.1, C.real_tree_edges a b edge.2.2, ?_⟩
  intro same
  rcases same with ⟨rfl, rfl⟩
  exact notTree edge.2.2

end LNF

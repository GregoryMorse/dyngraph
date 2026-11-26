module
public import ChainMarkedConeCounting
public import SubtreeDecoration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem option_map_absent (f : V → W) (value : Option V) :
    Option.map f value = none ↔ value = none := by
  cases value <;> simp

theorem tree_ancestors_comparable {h a b v : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (first : TreeCone tree a v) (second : TreeCone tree b v) :
    TreeCone tree a b ∨ TreeCone tree b a := by
  rcases dominators_chain (tree.flow v)
    ((tree_cone_iff_domination tree vertices.elements vertices.complete).mp first)
    ((tree_cone_iff_domination tree vertices.elements vertices.complete).mp second) with before | after
  · exact Or.inl ((tree_cone_iff_domination tree vertices.elements vertices.complete).mpr before)
  · exact Or.inr ((tree_cone_iff_domination tree vertices.elements vertices.complete).mpr after)

theorem tree_root_child_ancestors {h p c : V} (tree : RootedParentTree V h)
    (child : TreeChild tree h c) (member : TreeCone tree p c) : p = h ∨ p = c := by
  cases member with
  | refl => exact Or.inr rfl
  | @tail q _ path edge =>
    have qRoot : q = h := edge.2.trans child.2
    exact Or.inl (tree_cone_root_only tree (qRoot ▸ path))

theorem tree_ancestor_in_root_child {h p c v : V} (vertices : FiniteListing V)
    (tree : RootedParentTree V h) (child : TreeChild tree h c)
    (insidePoint : TreeCone tree c v) (ancestor : TreeCone tree p v) (different : p ≠ h) :
    TreeCone tree c p := by
  rcases tree_ancestors_comparable vertices tree ancestor insidePoint with before | insideAncestor
  · rcases tree_root_child_ancestors tree child before with atRoot | atChild
    · exact False.elim (different atRoot)
    · exact atChild.symm ▸ Reach.refl
  · exact insideAncestor

/-- Every nonroot focus condition in an extracted cone is the same
condition on the original sibling cell. No escape bit is constrained. -/
theorem restricted_cone_focus_absent {h c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (proper : c ≠ h) (v : SubtreeVertex tree c)
    (different : v ≠ subtreeRoot tree c) :
    assembledFocus (coneStripRoot (restrictConeLocals inputs proper)) v = none ↔
      assembledFocus inputs v.val = none := by
  let subtree := restrictParentTree tree c
  let p := subtree.parent v
  have child : TreeChild subtree p v := ⟨different, rfl⟩
  have oldChild : TreeChild tree p.val v.val := (restricted_tree_child_iff tree c p v).mp child
  rw [assembled_focus_child (coneStripRoot (restrictConeLocals inputs proper)) child,
    assembled_focus_child inputs oldChild]
  refine Iff.trans (option_map_absent Subtype.val _) (Iff.trans ?_ (option_map_absent Subtype.val _).symm)
  change Option.map (subtreeChildLabels tree c p).forward
    ((inputs.assemblies p.val).val.fst.val ((subtreeChildLabels tree c p).backward ⟨v, child⟩)) = none ↔ _
  exact option_map_absent (subtreeChildLabels tree c p).forward _

/-- An UP chain into a child cone has exactly two pieces: the child root
must be an UP root of the top sibling forest, and the marked point must
have an UP chain within its independently decorated cone. -/
theorem all_up_chain_child_cone {h c : V} {tree : RootedParentTree V h}
    (vertices : FiniteListing V) (inputs : TreeLocalData tree)
    (child : TreeChild tree h c) (point : SubtreeVertex tree c) :
    AllUpTreeChain tree (assembledFocus inputs) point.val ↔
      (inputs.assemblies h).val.fst.val ⟨c, child⟩ = none ∧
        AllUpTreeChain (restrictParentTree tree c)
          (assembledFocus (coneStripRoot (restrictConeLocals inputs child.1))) point := by
  constructor
  · intro chain
    refine ⟨?_, ?_⟩
    · have up := chain c point.property child.1
      rw [assembled_focus_child inputs child] at up
      exact (option_map_absent Subtype.val _).mp up
    · intro p member different
      apply (restricted_cone_focus_absent inputs child.1 p different).mpr
      exact chain p.val ((restricted_tree_cone_iff tree c p point).mp member)
        (proper_subtree_vertex_not_old_root tree child.1 p)
  · intro ⟨topRoot, innerChain⟩ p ancestor different
    have insideAncestor := tree_ancestor_in_root_child vertices tree child point.property ancestor different
    by_cases atChild : p = c
    · subst p
      rw [assembled_focus_child inputs child, topRoot]
      rfl
    · let p' : SubtreeVertex tree c := ⟨p, insideAncestor⟩
      have notLocalRoot : p' ≠ subtreeRoot tree c := fun same => atChild (congrArg Subtype.val same)
      exact (restricted_cone_focus_absent inputs child.1 p' notLocalRoot).mp
        (innerChain p' ((restricted_tree_cone_iff tree c p' point).mpr ancestor) notLocalRoot)

end ReducibleFlow.Formal


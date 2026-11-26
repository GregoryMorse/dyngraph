module
public import ChildConeDescent
public import RootedParentTreeIsomorphisms

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

open Classical

def rootedParentTreeChildJoin (tree : RootedParentTree V h) : Sum Unit (ChildConeDomain tree h) → V
  | .inl _ => h
  | .inr vertex => vertex.snd.val

noncomputable def rootedParentTreeChildSplit (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (vertex : V) : Sum Unit (ChildConeDomain tree h) :=
  if root : vertex = h then .inl ()
  else .inr (properToChildCone vertices tree h ⟨vertex, tree.flow vertex, root⟩)

theorem rooted_parent_tree_child_join_split (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (vertex : V) : rootedParentTreeChildJoin tree (rootedParentTreeChildSplit vertices tree vertex) = vertex := by
  unfold rootedParentTreeChildSplit
  split
  · exact (by assumption : vertex = h).symm
  · rfl

theorem rooted_parent_tree_child_split_join (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (vertex : Sum Unit (ChildConeDomain tree h)) :
    rootedParentTreeChildSplit vertices tree (rootedParentTreeChildJoin tree vertex) = vertex := by
  classical
  cases vertex with
  | inl root => cases root; simp [rootedParentTreeChildSplit, rootedParentTreeChildJoin]
  | inr vertex =>
    have nonroot := (childConeToProper tree h vertex).property.2
    unfold rootedParentTreeChildSplit
    exact (dite_eq_right nonroot).trans
      (congrArg Sum.inr (child_cone_proper_child_cone vertices tree h vertex))

noncomputable def rootedParentTreeChildLabels (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    LabelIso (Sum Unit (ChildConeDomain tree h)) V where
  forward := rootedParentTreeChildJoin tree
  backward := rootedParentTreeChildSplit vertices tree
  left_inverse := rooted_parent_tree_child_split_join vertices tree
  right_inverse := rooted_parent_tree_child_join_split vertices tree

theorem rooted_parent_tree_child_join_root (tree : RootedParentTree V h) :
    rootedParentTreeChildJoin tree (.inl ()) = h := rfl

theorem rooted_parent_tree_child_join_subtree_root (tree : RootedParentTree V h)
    (child : SiblingVertex tree h) :
    tree.parent (rootedParentTreeChildJoin tree (.inr ⟨child, subtreeRoot tree child.val⟩)) = h := child.property.2

theorem rooted_parent_tree_child_join_nonroot_parent (tree : RootedParentTree V h)
    (child : SiblingVertex tree h) (vertex : SubtreeVertex tree child.val)
    (nonroot : vertex ≠ subtreeRoot tree child.val) :
    tree.parent (rootedParentTreeChildJoin tree (.inr ⟨child, vertex⟩)) =
      rootedParentTreeChildJoin tree (.inr ⟨child, (restrictParentTree tree child.val).parent vertex⟩) := by
  have different : vertex.val ≠ child.val := fun same => nonroot (Subtype.ext same)
  exact (congrArg Subtype.val (subtree_parent_nonroot tree child.val vertex different)).symm

def rootedParentTreeRootSubtreeLabels (tree : RootedParentTree V h) : LabelIso V (SubtreeVertex tree h) where
  forward vertex := ⟨vertex, tree.flow vertex⟩
  backward := Subtype.val
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem rooted_parent_tree_root_subtree_length (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    (subtreeListing vertices tree h).elements.length = vertices.elements.length :=
  (bijection_listing_length vertices (subtreeListing vertices tree h)
    (rootedParentTreeRootSubtreeLabels tree).forward (rootedParentTreeRootSubtreeLabels tree).backward
    (rootedParentTreeRootSubtreeLabels tree).left_inverse (rootedParentTreeRootSubtreeLabels tree).right_inverse).symm

/-- Recursion on each actual child tree strictly decreases the original
finite carrier size, derived from the literal descendant partition. -/
theorem rooted_parent_tree_child_subtree_smaller (vertices : FiniteListing V) (tree : RootedParentTree V h)
    (child : SiblingVertex tree h) :
    (subtreeListing vertices tree child.val).elements.length < vertices.elements.length := by
  have smaller := child_cone_strictly_smaller vertices tree child.property
  rw [cardinality_from_listing _ (subtreeListing vertices tree child.val),
    cardinality_from_listing _ (subtreeListing vertices tree h), rooted_parent_tree_root_subtree_length] at smaller
  exact smaller

end ReducibleFlow.Formal


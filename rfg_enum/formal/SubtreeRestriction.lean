module
public import RootedTree
public import InducedGraph

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SubtreeVertex {h : V} (tree : RootedParentTree V h) (c : V) := {v // TreeCone tree c v}

def subtreeRoot {h : V} (tree : RootedParentTree V h) (c : V) : SubtreeVertex tree c := ⟨c, .refl⟩

noncomputable def subtreeParent {h : V} (tree : RootedParentTree V h) (c : V)
    (v : SubtreeVertex tree c) : SubtreeVertex tree c := by
  classical
  exact if root : v.val = c then subtreeRoot tree c else
    ⟨tree.parent v.val, tree_cone_parent tree v.property root⟩

theorem subtree_parent_root {h : V} (tree : RootedParentTree V h) (c : V) :
    subtreeParent tree c (subtreeRoot tree c) = subtreeRoot tree c := by
  classical
  unfold subtreeParent
  split
  · rfl
  · rename_i different
    exact False.elim (different rfl)

theorem subtree_parent_nonroot {h : V} (tree : RootedParentTree V h) (c : V)
    (v : SubtreeVertex tree c) (different : v.val ≠ c) :
    subtreeParent tree c v = ⟨tree.parent v.val, tree_cone_parent tree v.property different⟩ := by
  classical
  unfold subtreeParent
  split
  · rename_i same
    exact False.elim (different same)
  · rfl

def SubtreeArc {h : V} (tree : RootedParentTree V h) (c : V)
    (a b : SubtreeVertex tree c) : Prop := b ≠ subtreeRoot tree c ∧ a = subtreeParent tree c b

theorem subtree_arc_iff {h : V} (tree : RootedParentTree V h) (c : V)
    (a b : SubtreeVertex tree c) : SubtreeArc tree c a b ↔ TreeArc tree a.val b.val := by
  classical
  constructor
  · intro ⟨different, parent⟩
    have notRoot : b.val ≠ c := fun same => different (Subtype.ext same)
    have notOldRoot : b.val ≠ h := by
      intro same
      have rootCone : TreeCone tree c h := by simpa only [same] using b.property
      have cRoot : c = h := tree_cone_root_only tree rootCone
      exact notRoot (same.trans cRoot.symm)
    refine ⟨notOldRoot, ?_⟩
    have projected := congrArg Subtype.val parent
    simpa only [subtree_parent_nonroot tree c b notRoot] using projected
  · intro edge
    have notRoot : b.val ≠ c := by
      intro same
      exact tree.acyclic a.val b.val edge (same.symm ▸ a.property)
    refine ⟨fun same => notRoot (congrArg Subtype.val same), ?_⟩
    apply Subtype.ext
    simpa only [subtree_parent_nonroot tree c b notRoot] using edge.2

theorem subtree_arcs_acyclic {h : V} (tree : RootedParentTree V h) (c : V) :
    Acyclic (SubtreeArc tree c) := by
  intro a b edge back
  exact tree.acyclic a.val b.val ((subtree_arc_iff tree c a b).mp edge)
    (reach_map Subtype.val (fun x y e => (subtree_arc_iff tree c x y).mp e) back)

theorem tree_reach_confined {h c a b : V} (tree : RootedParentTree V h)
    (start : TreeCone tree c a) (path : Reach (TreeArc tree) a b) :
    Reach (inside (TreeArc tree) (TreeCone tree c)) a b := by
  induction path with
  | refl => exact .refl
  | @tail x y before edge ih =>
    have xInside := reach_trans start before
    exact .tail ih ⟨xInside, .tail xInside edge, edge⟩

theorem subtree_root_flow {h : V} (tree : RootedParentTree V h) (c : V) :
    Flow (SubtreeArc tree c) (subtreeRoot tree c) := by
  intro v
  have confined := tree_reach_confined tree (show TreeCone tree c c from .refl) v.property
  have lifted := reach_subtype_lift (show TreeCone tree c c from .refl) v.property confined
  exact reach_mono (fun a b edge => (subtree_arc_iff tree c a b).mpr edge) lifted

/-- The genuine restriction of an independent parent tree to a descendant cone. -/
noncomputable def restrictParentTree {h : V} (tree : RootedParentTree V h) (c : V) :
    RootedParentTree (SubtreeVertex tree c) (subtreeRoot tree c) where
  parent := subtreeParent tree c
  root := subtree_parent_root tree c
  acyclic := subtree_arcs_acyclic tree c
  flow := subtree_root_flow tree c

theorem restricted_tree_arc_iff {h : V} (tree : RootedParentTree V h) (c : V)
    (a b : SubtreeVertex tree c) :
    TreeArc (restrictParentTree tree c) a b ↔ TreeArc tree a.val b.val :=
  subtree_arc_iff tree c a b

theorem restricted_tree_cone_iff {h : V} (tree : RootedParentTree V h) (c : V)
    (a b : SubtreeVertex tree c) :
    TreeCone (restrictParentTree tree c) a b ↔ TreeCone tree a.val b.val := by
  constructor
  · exact reach_map Subtype.val (fun x y edge => (restricted_tree_arc_iff tree c x y).mp edge)
  · intro path
    have confined := tree_reach_confined tree a.property path
    have lifted := reach_subtype_lift a.property b.property confined
    exact reach_mono (fun x y edge => (restricted_tree_arc_iff tree c x y).mpr edge) lifted

theorem restricted_tree_child_iff {h : V} (tree : RootedParentTree V h) (c : V)
    (p v : SubtreeVertex tree c) :
    TreeChild (restrictParentTree tree c) p v ↔ TreeChild tree p.val v.val := by
  have arcs := restricted_tree_arc_iff tree c p v
  exact ⟨fun child => (show TreeArc tree p.val v.val from arcs.mp ⟨child.1, child.2.symm⟩)
      |>.imp_right Eq.symm,
    fun child => (show TreeArc (restrictParentTree tree c) p v from arcs.mpr ⟨child.1, child.2.symm⟩)
      |>.imp_right Eq.symm⟩

end ReducibleFlow.Formal


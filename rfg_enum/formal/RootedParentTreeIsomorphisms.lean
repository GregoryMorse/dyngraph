module
public import SubtreeRestriction
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w
variable {V : Type u} {W : Type v} {X : Type w} {h : V} {j : W} {k : X}

/-- Literal rooted parent-tree isomorphisms preserve the designated root
and every actual parent value. -/
structure RootedParentTreeIso (first : RootedParentTree V h) (second : RootedParentTree W j) where
  labels : LabelIso V W
  root : labels.forward h = j
  parent : ∀ vertex, labels.forward (first.parent vertex) = second.parent (labels.forward vertex)

def RootedParentTreeIso.symm {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) : RootedParentTreeIso second first where
  labels := iso.labels.symm
  root := (congrArg iso.labels.backward iso.root).symm.trans (iso.labels.left_inverse h)
  parent vertex := by
    have carried := congrArg iso.labels.backward (iso.parent (iso.labels.backward vertex))
    rw [iso.labels.right_inverse, iso.labels.left_inverse] at carried
    exact carried.symm

def RootedParentTreeIso.trans {first : RootedParentTree V h} {second : RootedParentTree W j}
    {third : RootedParentTree X k} (left : RootedParentTreeIso first second)
    (right : RootedParentTreeIso second third) : RootedParentTreeIso first third where
  labels := left.labels.trans right.labels
  root := (congrArg right.labels.forward left.root).trans right.root
  parent vertex := (congrArg right.labels.forward (left.parent vertex)).trans
    (right.parent (left.labels.forward vertex))

theorem rooted_parent_tree_iso_child {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) (parent child : V) :
    TreeChild second (iso.labels.forward parent) (iso.labels.forward child) ↔ TreeChild first parent child := by
  constructor
  · intro ⟨nonroot, carried⟩
    refine ⟨fun root => nonroot ((congrArg iso.labels.forward root).trans iso.root), ?_⟩
    exact label_iso_injective iso.labels ((iso.parent child).trans carried)
  · intro ⟨nonroot, carried⟩
    refine ⟨fun root => nonroot (label_iso_injective iso.labels (root.trans iso.root.symm)), ?_⟩
    exact (iso.parent child).symm.trans (congrArg iso.labels.forward carried)

theorem rooted_parent_tree_iso_arc {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) (a b : V) :
    TreeArc second (iso.labels.forward a) (iso.labels.forward b) ↔ TreeArc first a b := by
  have children := rooted_parent_tree_iso_child iso a b
  exact ⟨fun edge => (children.mp ⟨edge.1, edge.2.symm⟩).imp_right Eq.symm,
    fun edge => (children.mpr ⟨edge.1, edge.2.symm⟩).imp_right Eq.symm⟩

theorem rooted_parent_tree_iso_cone {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) (a b : V) :
    TreeCone second (iso.labels.forward a) (iso.labels.forward b) ↔ TreeCone first a b := by
  constructor
  · intro path
    have restored := reach_map iso.labels.backward
      (fun a b arc => (rooted_parent_tree_iso_arc iso.symm a b).mpr arc) path
    simpa only [TreeCone, iso.labels.left_inverse] using restored
  · exact reach_map iso.labels.forward (fun a b arc => (rooted_parent_tree_iso_arc iso a b).mpr arc)

def rootedParentTreeIsoRootChildLabels {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) :
    LabelIso {vertex // TreeChild first h vertex} {vertex // TreeChild second j vertex} where
  forward vertex := ⟨iso.labels.forward vertex.val, by
    have carried := (rooted_parent_tree_iso_child iso h vertex.val).mpr vertex.property
    exact ⟨carried.1, carried.2.trans iso.root⟩⟩
  backward vertex := ⟨iso.labels.backward vertex.val, by
    have carried := (rooted_parent_tree_iso_child iso.symm j vertex.val).mpr vertex.property
    exact ⟨carried.1, carried.2.trans iso.symm.root⟩⟩
  left_inverse vertex := Subtype.ext (iso.labels.left_inverse vertex.val)
  right_inverse vertex := Subtype.ext (iso.labels.right_inverse vertex.val)

def rootedParentTreeIsoSubtreeLabels {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) (source : V) (target : W)
    (carried : iso.labels.forward source = target) :
    LabelIso (SubtreeVertex first source) (SubtreeVertex second target) where
  forward vertex := ⟨iso.labels.forward vertex.val, by
    have cone := (rooted_parent_tree_iso_cone iso source vertex.val).mpr vertex.property
    exact carried ▸ cone⟩
  backward vertex := ⟨iso.labels.backward vertex.val, by
    have cone : TreeCone second (iso.labels.forward source) (iso.labels.forward (iso.labels.backward vertex.val)) := by
      rw [carried, iso.labels.right_inverse]
      exact vertex.property
    exact (rooted_parent_tree_iso_cone iso source _).mp cone⟩
  left_inverse vertex := Subtype.ext (iso.labels.left_inverse vertex.val)
  right_inverse vertex := Subtype.ext (iso.labels.right_inverse vertex.val)

/-- A root-preserving isomorphism restricts to the actual descendant
subtrees, with their clamped local root parents preserved exactly. -/
def rootedParentTreeIsoSubtree {first : RootedParentTree V h} {second : RootedParentTree W j}
    (iso : RootedParentTreeIso first second) (source : V) (target : W)
    (carried : iso.labels.forward source = target) :
    RootedParentTreeIso (restrictParentTree first source) (restrictParentTree second target) where
  labels := rootedParentTreeIsoSubtreeLabels iso source target carried
  root := Subtype.ext carried
  parent vertex := by
    by_cases root : vertex.val = source
    · have rootVertex : vertex = subtreeRoot first source := Subtype.ext root
      cases rootVertex
      have targetRoot : (rootedParentTreeIsoSubtreeLabels iso source target carried).forward
          (subtreeRoot first source) = subtreeRoot second target := Subtype.ext carried
      simp only [restrictParentTree, subtree_parent_root, targetRoot]
    · have targetNonroot : ((rootedParentTreeIsoSubtreeLabels iso source target carried).forward vertex).val ≠ target :=
        fun same => root (label_iso_injective iso.labels (same.trans carried.symm))
      change _ = subtreeParent second target _
      rw [subtree_parent_nonroot second target _ targetNonroot]
      apply Subtype.ext
      exact (congrArg iso.labels.forward (congrArg Subtype.val
        (subtree_parent_nonroot first source vertex root))).trans (iso.parent vertex.val)

end ReducibleFlow.Formal


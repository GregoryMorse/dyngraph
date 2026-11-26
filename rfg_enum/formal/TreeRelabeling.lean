module
public import LabelIso
public import RootedTree
public import ConeRootBit
public import FocusRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def relabeledParent {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) (v : W) : W :=
  iso.forward (tree.parent (iso.backward v))

def RelabeledTreeArc {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) (a b : W) : Prop :=
  b ≠ iso.forward h ∧ a = relabeledParent iso tree b

theorem relabeled_tree_arc_iff {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) (a b : W) :
    RelabeledTreeArc iso tree a b ↔ TreeArc tree (iso.backward a) (iso.backward b) := by
  constructor
  · intro ⟨notRoot, parent⟩
    refine ⟨fun same => notRoot ((iso.right_inverse b).symm.trans (congrArg iso.forward same)), ?_⟩
    have projected := congrArg iso.backward parent
    simpa only [relabeledParent, iso.left_inverse] using projected
  · intro ⟨notRoot, parent⟩
    refine ⟨fun same => notRoot ((congrArg iso.backward same).trans (iso.left_inverse h)), ?_⟩
    exact (iso.right_inverse a).symm.trans (congrArg iso.forward parent)

def transportParentTree {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) :
    RootedParentTree W (iso.forward h) where
  parent := relabeledParent iso tree
  root := by simp only [relabeledParent, iso.left_inverse, tree.root]
  acyclic := by
    intro a b edge back
    exact tree.acyclic _ _ ((relabeled_tree_arc_iff iso tree a b).mp edge)
      (reach_map iso.backward (fun x y e => (relabeled_tree_arc_iff iso tree x y).mp e) back)
  flow := by
    intro v
    have original : Reach (TreeArc tree) h (iso.backward v) := tree.flow (iso.backward v)
    have mapped : Reach (RelabeledTreeArc iso tree) (iso.forward h) (iso.forward (iso.backward v)) :=
      reach_map (E := TreeArc tree) (F := RelabeledTreeArc iso tree) iso.forward (fun a b edge =>
        (relabeled_tree_arc_iff iso tree (iso.forward a) (iso.forward b)).mpr
          (by simpa only [TreeArc, iso.left_inverse] using edge)) original
    change Reach (RelabeledTreeArc iso tree) (iso.forward h) v
    simpa only [iso.right_inverse] using mapped

theorem relabeled_tree_child_iff {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) (a b : W) :
    TreeChild (transportParentTree iso tree) a b ↔ TreeChild tree (iso.backward a) (iso.backward b) := by
  have arcs := relabeled_tree_arc_iff iso tree a b
  exact ⟨fun child => (arcs.mp ⟨child.1, child.2.symm⟩).imp_right Eq.symm,
    fun child => (arcs.mpr ⟨child.1, child.2.symm⟩).imp_right Eq.symm⟩

def relabeledChildLabels {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) (v : W) :
    LabelIso (SiblingVertex tree (iso.backward v)) (SiblingVertex (transportParentTree iso tree) v) where
  forward := fun child => ⟨iso.forward child.val,
    (relabeled_tree_child_iff iso tree v (iso.forward child.val)).mpr
      (by simpa only [iso.left_inverse] using child.property)⟩
  backward := fun child => ⟨iso.backward child.val, (relabeled_tree_child_iff iso tree v child.val).mp child.property⟩
  left_inverse := fun child => Subtype.ext (iso.left_inverse child.val)
  right_inverse := fun child => Subtype.ext (iso.right_inverse child.val)

def transportConeLocals {h : V} (iso : LabelIso V W) {tree : RootedParentTree V h}
    (inputs : ConeTreeLocalData tree) : ConeTreeLocalData (transportParentTree iso tree) where
  assemblies := fun v => transportFocusAssembly (relabeledChildLabels iso tree v)
    (inputs.assemblies (iso.backward v))
  escape := fun v => inputs.escape (iso.backward v)
  childlessEscape := by
    intro v childless
    apply inputs.childlessEscape (iso.backward v)
    intro c child
    let label := (relabeledChildLabels iso tree v).forward ⟨c, child⟩
    exact childless label.val label.property

end ReducibleFlow.Formal


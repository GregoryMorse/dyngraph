module
public import SubtreeRestriction
public import FocusRelabeling
public import ConeCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def subtreeChildLabels {h : V} (tree : RootedParentTree V h) (c : V) (p : SubtreeVertex tree c) :
    LabelIso (SiblingVertex tree p.val) (SiblingVertex (restrictParentTree tree c) p) where
  forward := fun child =>
    let target : SubtreeVertex tree c :=
      ⟨child.val, reach_trans p.property (reach_edge ⟨child.property.1, child.property.2.symm⟩)⟩
    ⟨target, (restricted_tree_child_iff tree c p target).mpr child.property⟩
  backward := fun child =>
    ⟨child.val.val, (restricted_tree_child_iff tree c p child.val).mp child.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem subtree_childless_iff {h : V} (tree : RootedParentTree V h) (c : V) (p : SubtreeVertex tree c) :
    (∀ v, ¬ TreeChild (restrictParentTree tree c) p v) ↔ ∀ v, ¬ TreeChild tree p.val v := by
  constructor
  · intro childless v child
    let label := (subtreeChildLabels tree c p).forward ⟨v, child⟩
    exact childless label.val label.property
  · intro childless v child
    exact childless v.val ((restricted_tree_child_iff tree c p v).mp child)

theorem proper_subtree_vertex_not_old_root {h c : V} (tree : RootedParentTree V h)
    (proper : c ≠ h) (v : SubtreeVertex tree c) : v.val ≠ h := by
  intro same
  have rootCone : TreeCone tree c h := by simpa only [same] using v.property
  exact proper (tree_cone_root_only tree rootCone)

/-- Restriction preserves every local cell and every escape bit in the cone,
including its root bit, which is lost by an ordinary flat-root restriction. -/
def restrictConeLocals {h c : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree)
    (proper : c ≠ h) : ConeTreeLocalData (restrictParentTree tree c) where
  assemblies := fun p => transportFocusAssembly (subtreeChildLabels tree c p) (inputs.assemblies p.val)
  escape := fun v => inputs.escape v.val
  childlessEscape := fun v childless => inputs.childlessEscape v.val
    (proper_subtree_vertex_not_old_root tree proper v)
    ((subtree_childless_iff tree c v).mp childless)

noncomputable def extractDecoratedCone {h c : V} {tree : RootedParentTree V h} (inputs : TreeLocalData tree)
    (proper : c ≠ h) : RootedConeData (SubtreeVertex tree c) (subtreeRoot tree c) :=
  ⟨restrictParentTree tree c, restrictConeLocals inputs proper⟩

theorem restricted_cone_escape_exact {h c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (proper : c ≠ h) (v : SubtreeVertex tree c) :
    (restrictConeLocals inputs proper).escape v = inputs.escape v.val := rfl

theorem restricted_cone_root_bit_exact {h c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (proper : c ≠ h) :
    (restrictConeLocals inputs proper).escape (subtreeRoot tree c) = inputs.escape c := rfl

theorem restricted_cone_cell_roundtrip {h c : V} {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (proper : c ≠ h) (p : SubtreeVertex tree c) :
    transportFocusAssembly (subtreeChildLabels tree c p).symm
      ((restrictConeLocals inputs proper).assemblies p) = inputs.assemblies p.val :=
  focus_assembly_transport_roundtrip _ _

end ReducibleFlow.Formal


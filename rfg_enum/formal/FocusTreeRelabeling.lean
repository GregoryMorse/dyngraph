module
public import FocusComponentEnumeration
public import FiniteLabeling
public import TreeRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def castTreeRoot {first second : V} (same : first = second)
    (tree : RootedParentTree V first) : RootedParentTree V second := same ▸ tree

theorem cast_tree_root_parent {first second : V} (same : first = second)
    (tree : RootedParentTree V first) : (castTreeRoot same tree).parent = tree.parent := by
  cases same
  rfl

def transportTreeBack (iso : LabelIso V W) (h : V)
    (tree : RootedParentTree W (iso.forward h)) : RootedParentTree V h :=
  castTreeRoot (iso.left_inverse h) (transportParentTree iso.symm tree)

theorem tree_transport_back_inverse {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h) :
    transportTreeBack iso h (transportParentTree iso tree) = tree := by
  apply rooted_parent_tree_ext
  refine (cast_tree_root_parent (iso.left_inverse h)
    (transportParentTree iso.symm (transportParentTree iso tree))).trans ?_
  funext v
  simp only [transportParentTree, relabeledParent, LabelIso.symm, iso.left_inverse]

theorem tree_transport_forward_inverse {h : V} (iso : LabelIso V W)
    (tree : RootedParentTree W (iso.forward h)) :
    transportParentTree iso (transportTreeBack iso h tree) = tree := by
  apply rooted_parent_tree_ext
  funext v
  change iso.forward ((transportTreeBack iso h tree).parent (iso.backward v)) = tree.parent v
  have casted := congrFun (cast_tree_root_parent (iso.left_inverse h)
    (transportParentTree iso.symm tree)) (iso.backward v)
  refine (congrArg iso.forward casted).trans ?_
  simp only [transportParentTree, relabeledParent, LabelIso.symm, iso.right_inverse]

def parentTreeLabels (iso : LabelIso V W) (h : V) :
    LabelIso (RootedParentTree V h) (RootedParentTree W (iso.forward h)) :=
  ⟨transportParentTree iso, transportTreeBack iso h,
    tree_transport_back_inverse iso, tree_transport_forward_inverse iso⟩

theorem transported_tree_branch_iff {h : V} (iso : LabelIso V W)
    (tree : RootedParentTree V h) (v : W) :
    TreeBranch (transportParentTree iso tree) v ↔ TreeBranch tree (iso.backward v) := by
  constructor
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨iso.backward d, iso.backward e,
      fun same => different (label_iso_backward_injective iso same),
      (relabeled_tree_arc_iff iso tree v d).mp first,
      (relabeled_tree_arc_iff iso tree v e).mp second⟩
  · rintro ⟨d, e, different, first, second⟩
    exact ⟨iso.forward d, iso.forward e,
      fun same => different (label_iso_injective iso same),
      (relabeled_tree_arc_iff iso tree v (iso.forward d)).mpr
        (by simpa only [iso.left_inverse] using first),
      (relabeled_tree_arc_iff iso tree v (iso.forward e)).mpr
        (by simpa only [iso.left_inverse] using second)⟩

def transportTreeDirect {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h)
    (direct : TreeDirectSet tree) : TreeDirectSet (transportParentTree iso tree) :=
  ⟨fun v => direct.val (iso.backward v), fun v => (direct.property (iso.backward v)).imp id
    ((transported_tree_branch_iff iso tree v).mpr)⟩

def recoverTreeDirect {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h)
    (direct : TreeDirectSet (transportParentTree iso tree)) : TreeDirectSet tree :=
  ⟨fun v => direct.val (iso.forward v), fun v => (direct.property (iso.forward v)).imp id
    (fun branch => by
      simpa only [iso.left_inverse] using (transported_tree_branch_iff iso tree (iso.forward v)).mp branch)⟩

theorem tree_direct_back_inverse {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h)
    (direct : TreeDirectSet tree) :
    recoverTreeDirect iso tree (transportTreeDirect iso tree direct) = direct := by
  apply Subtype.ext
  funext v
  exact congrArg direct.val (iso.left_inverse v)

theorem tree_direct_forward_inverse {h : V} (iso : LabelIso V W) (tree : RootedParentTree V h)
    (direct : TreeDirectSet (transportParentTree iso tree)) :
    transportTreeDirect iso tree (recoverTreeDirect iso tree direct) = direct := by
  apply Subtype.ext
  funext v
  exact congrArg direct.val (iso.right_inverse v)

theorem tree_direct_count_relabel {h : V} (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (tree : RootedParentTree V h) :
    finiteCardinality ⟨treeDirectListing source tree⟩ =
      finiteCardinality ⟨treeDirectListing target (transportParentTree iso tree)⟩ :=
  cardinality_bijection _ _ (transportTreeDirect iso tree) (recoverTreeDirect iso tree)
    (tree_direct_back_inverse iso tree) (tree_direct_forward_inverse iso tree)

theorem weighted_focus_tree_count_relabel {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) :
    weightedFocusTreeCount source h = weightedFocusTreeCount target j := by
  cases roots
  exact weighted_sum_relabel (rootedParentTreeListing source h)
    (rootedParentTreeListing target (iso.forward h)) (parentTreeLabels iso h)
    (fun tree => finiteCardinality ⟨treeDirectListing source tree⟩)
    (fun tree => finiteCardinality ⟨treeDirectListing target tree⟩)
    (tree_direct_count_relabel source target iso)

theorem weighted_focus_tree_count_equal_size {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) :
    weightedFocusTreeCount source h = weightedFocusTreeCount target j :=
  weighted_focus_tree_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same)

theorem weighted_focus_tree_root_independent (vertices : FiniteListing V) (h j : V) :
    weightedFocusTreeCount vertices h = weightedFocusTreeCount vertices j :=
  weighted_focus_tree_count_relabel vertices vertices (swapLabelIso h j) (swap_labels_first h j)

noncomputable def FocusTreeNumber : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * weightedFocusTreeCount (finListing (n + 1)) ⟨0, by omega⟩

/-- The content of an unordered tree block includes the choice of its root. -/
theorem weighted_focus_pointed_tree_by_size (vertices : FiniteListing V) (h : V) :
    vertices.elements.length * weightedFocusTreeCount vertices h = FocusTreeNumber vertices.elements.length := by
  have positive := finite_listing_positive vertices h
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [size, FocusTreeNumber]
  apply congrArg (fun count => (n + 1) * count)
  exact weighted_focus_tree_count_equal_size vertices (finListing (n + 1))
    (by rw [fin_listing_length]; exact size)

end ReducibleFlow.Formal


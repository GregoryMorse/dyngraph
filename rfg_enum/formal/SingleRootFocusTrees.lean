module
public import FocusGraftRootChoices

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def FocusOnlyRoot (forest : RootedFocusForest V) (root : V) : Prop :=
  forest.val root = none ∧ ∀ v, forest.val v = none → v = root

def treeParentForest {h : V} (tree : RootedParentTree V h) : ParentForest V (fun v => v ≠ h) where
  parent := tree.parent
  fixed := by
    intro v absent
    have same : v = h := Classical.byContradiction absent
    exact same ▸ tree.root
  acyclic := tree.acyclic

noncomputable def treeRootFocus {h : V} (tree : RootedParentTree V h) : RootedFocusForest V :=
  parentFocusForest (treeParentForest tree)

theorem tree_root_focus_absent {h : V} (tree : RootedParentTree V h) (v : V) :
    (treeRootFocus tree).val v = none ↔ v = h := by
  classical
  by_cases same : v = h
  · simp [treeRootFocus, parentFocusForest, same]
  · simp [treeRootFocus, parentFocusForest, same]

theorem tree_root_focus_only_root {h : V} (tree : RootedParentTree V h) :
    FocusOnlyRoot (treeRootFocus tree) h :=
  ⟨(tree_root_focus_absent tree h).mpr rfl, fun v absent => (tree_root_focus_absent tree v).mp absent⟩

theorem only_root_nonroot_iff (forest : RootedFocusForest V) (root : V)
    (onlyRoot : FocusOnlyRoot forest root) (v : V) : focusNonroots forest v ↔ v ≠ root := by
  constructor
  · intro present same
    exact present (same ▸ onlyRoot.1)
  · intro different absent
    exact different (onlyRoot.2 v absent)

/-- A forest with exactly one root is a genuine parent tree. Its flow
condition is derived by resolving the forest owners, not added as a premise. -/
noncomputable def onlyRootFocusTree (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (root : V) (onlyRoot : FocusOnlyRoot forest root) : RootedParentTree V root where
  parent := focusTotalParent forest
  root := by simp [focusTotalParent, onlyRoot.1]
  acyclic := by
    have edges : ∀ a b, (b ≠ root ∧ a = focusTotalParent forest b) →
        ParentForestArc (focusParentForest forest) a b :=
      fun a b edge => ⟨(only_root_nonroot_iff forest root onlyRoot b).mpr edge.1, edge.2⟩
    intro a b edge back
    exact (focusParentForest forest).acyclic a b (edges a b edge) (reach_mono edges back)
  flow := by
    let owners := resolveForestOwners (focusParentForest forest) vertices
    intro v
    have ownerRoot : owners.owner v = root :=
      onlyRoot.2 (owners.owner v) (Classical.byContradiction (owners.root v))
    have path := forest_owner_path (focusParentForest forest) vertices owners v
    rw [ownerRoot] at path
    exact reach_mono (fun a b edge =>
      ⟨(only_root_nonroot_iff forest root onlyRoot b).mp edge.1, edge.2⟩) path

theorem only_root_focus_tree_inverse (vertices : FiniteListing V) (forest : RootedFocusForest V)
    (root : V) (onlyRoot : FocusOnlyRoot forest root) :
    treeRootFocus (onlyRootFocusTree vertices forest root onlyRoot) = forest := by
  classical
  apply Subtype.ext
  funext v
  simp only [treeRootFocus, parentFocusForest, treeParentForest, onlyRootFocusTree]
  by_cases present : focusNonroots forest v
  · have different := (only_root_nonroot_iff forest root onlyRoot v).mp present
    simp only [if_pos different]
    have rebuilt := @option_present_rebuild V (forest.val v) v (Classical.propDecidable _)
    change forest.val v ≠ none at present
    simpa only [if_pos present, focusTotalParent] using rebuilt
  · have absent : forest.val v = none := Classical.byContradiction present
    have same := onlyRoot.2 v absent
    simp only [same, ne_eq, not_true_eq_false, if_false]
    exact onlyRoot.1.symm

theorem rooted_tree_focus_inverse {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    onlyRootFocusTree vertices (treeRootFocus tree) h (tree_root_focus_only_root tree) = tree := by
  apply rooted_parent_tree_ext
  exact parent_focus_total_parent (treeParentForest tree)

abbrev OnlyRootFocusFamily (V : Type u) (root : V) :=
  {forest : RootedFocusForest V // FocusOnlyRoot forest root}

noncomputable def rootedTreeFocusLabels (vertices : FiniteListing V) (root : V) :
    LabelIso (RootedParentTree V root) (OnlyRootFocusFamily V root) where
  forward tree := ⟨treeRootFocus tree, tree_root_focus_only_root tree⟩
  backward forest := onlyRootFocusTree vertices forest.val root forest.property
  left_inverse := rooted_tree_focus_inverse vertices
  right_inverse forest := Subtype.ext (only_root_focus_tree_inverse vertices forest.val root forest.property)

theorem tree_root_focus_branch {h : V} (tree : RootedParentTree V h) (v : V) :
    ForestBranch (treeRootFocus tree) v ↔ TreeBranch tree v :=
  parent_focus_branch_iff (treeParentForest tree) v

def treeFocusDirect {h : V} (tree : RootedParentTree V h) (direct : TreeDirectSet tree) :
    ForestDirectSet (treeRootFocus tree) :=
  ⟨direct.val, fun v => (direct.property v).imp id ((tree_root_focus_branch tree v).mpr)⟩

def focusTreeDirect {h : V} (tree : RootedParentTree V h) (direct : ForestDirectSet (treeRootFocus tree)) :
    TreeDirectSet tree :=
  ⟨direct.val, fun v => (direct.property v).imp id ((tree_root_focus_branch tree v).mp)⟩

theorem tree_focus_direct_back {h : V} (tree : RootedParentTree V h) (direct : TreeDirectSet tree) :
    focusTreeDirect tree (treeFocusDirect tree direct) = direct := rfl

theorem tree_focus_direct_forward {h : V} (tree : RootedParentTree V h)
    (direct : ForestDirectSet (treeRootFocus tree)) :
    treeFocusDirect tree (focusTreeDirect tree direct) = direct := rfl

theorem single_root_direct_count {h : V} (vertices : FiniteListing V) (tree : RootedParentTree V h) :
    finiteCardinality ⟨treeDirectListing vertices tree⟩ =
      finiteCardinality ⟨forestDirectListing vertices (treeRootFocus tree)⟩ :=
  cardinality_bijection _ _ (treeFocusDirect tree) (focusTreeDirect tree)
    (tree_focus_direct_back tree) (tree_focus_direct_forward tree)

end ReducibleFlow.Formal


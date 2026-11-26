module
public import TreeLeafPruning
public import TreeCounting
public import GraphMassWeights
public import SumCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def restoredTreeParent {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩)
    (parent : Survivors v) (x : V) : V := by
  classical
  exact if removed : x = v then parent.val else (tree.parent ⟨x, removed⟩).val

def RestoredTreeArc {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩)
    (parent : Survivors v) (a b : V) : Prop :=
  b ≠ h ∧ a = restoredTreeParent different tree parent b

theorem restored_tree_parent_removed {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) :
    restoredTreeParent different tree parent v = parent.val := by
  classical
  simp [restoredTreeParent]

theorem restored_tree_parent_surviving {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩)
    (parent x : Survivors v) :
    restoredTreeParent different tree parent x.val = (tree.parent x).val := by
  classical
  simp [restoredTreeParent, x.property]

theorem restored_tree_leaf {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) :
    ∀ w, ¬ RestoredTreeArc different tree parent v w := by
  classical
  intro w edge
  change w ≠ h ∧ v = restoredTreeParent different tree parent w at edge
  by_cases removed : w = v
  · subst w
    rw [restored_tree_parent_removed] at edge
    exact parent.property edge.2.symm
  · have old : restoredTreeParent different tree parent w = (tree.parent ⟨w, removed⟩).val :=
      restored_tree_parent_surviving different tree parent ⟨w, removed⟩
    rw [old] at edge
    exact (tree.parent ⟨w, removed⟩).property edge.2.symm

theorem restored_tree_old_arc_iff {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩)
    (parent a b : Survivors v) :
    RestoredTreeArc different tree parent a.val b.val ↔ TreeArc tree a b := by
  rw [RestoredTreeArc, restored_tree_parent_surviving]
  exact ⟨fun edge => ⟨fun same => edge.1 (congrArg Subtype.val same), Subtype.ext edge.2⟩,
    fun edge => ⟨fun same => edge.1 (Subtype.ext same), congrArg Subtype.val edge.2⟩⟩

theorem reach_from_sink_equal {E : V → V → Prop} {v b : V}
    (sink : ∀ w, ¬ E v w) (path : Reach E v b) : b = v := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact False.elim (sink _ (ih ▸ edge))

noncomputable def restoreTreeLeaf {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) :
    RootedParentTree V h where
  parent := restoredTreeParent different tree parent
  root := by
    have old := restored_tree_parent_surviving different tree parent ⟨h, Ne.symm different⟩
    exact old.trans (congrArg Subtype.val tree.root)
  acyclic := by
    intro a b edge path
    have leaf := restored_tree_leaf different tree parent
    have source : a ≠ v := fun same => leaf b (same ▸ edge)
    have target : b ≠ v := by
      intro same
      subst b
      exact source (reach_from_sink_equal leaf path)
    have oldEdge := (restored_tree_old_arc_iff different tree parent ⟨a, source⟩ ⟨b, target⟩).mp edge
    have restricted := reach_delete_sink leaf target source path
    have lifted := reach_subtype_lift (S := fun x => x ≠ v) target source restricted
    exact tree.acyclic ⟨a, source⟩ ⟨b, target⟩ oldEdge
      (reach_mono (fun x y step => (restored_tree_old_arc_iff different tree parent x y).mp step) lifted)
  flow := by
    intro x
    have mapped : ∀ y : Survivors v, Reach (RestoredTreeArc different tree parent) h y.val := by
      intro y
      exact reach_map Subtype.val (fun a b edge =>
        (restored_tree_old_arc_iff different tree parent a b).mpr edge) (tree.flow y)
    by_cases removed : x = v
    · subst x
      exact .tail (mapped parent) ⟨different, (restored_tree_parent_removed different tree parent).symm⟩
    · exact mapped ⟨x, removed⟩

theorem restored_leaf_no_children {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) :
    ∀ w, ¬ TreeArc (restoreTreeLeaf different tree parent) v w :=
  restored_tree_leaf different tree parent

theorem restore_pruned_tree {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) :
    restoreTreeLeaf different (pruneTreeLeaf tree different leaf) ⟨tree.parent v, tree_parent_ne tree different⟩ = tree := by
  apply rooted_parent_tree_ext
  funext x
  classical
  by_cases removed : x = v
  · subst x
    exact restored_tree_parent_removed different _ _
  · exact restored_tree_parent_surviving different _ _ ⟨x, removed⟩

theorem prune_restored_tree {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) :
    pruneTreeLeaf (restoreTreeLeaf different tree parent) different
      (restored_leaf_no_children different tree parent) = tree := by
  apply rooted_parent_tree_ext
  funext x
  apply Subtype.ext
  exact restored_tree_parent_surviving different tree parent x

def TreeLeafFamily (V : Type u) (h v : V) :=
  {tree : RootedParentTree V h // ∀ w, ¬ TreeArc tree v w}

noncomputable def treeLeafSplit {h v : V} (different : v ≠ h) (tree : TreeLeafFamily V h v) :
    RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩ × Survivors v :=
  (pruneTreeLeaf tree.val different tree.property, ⟨tree.val.parent v, tree_parent_ne tree.val different⟩)

noncomputable def treeLeafMerge {h v : V} (different : v ≠ h)
    (data : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩ × Survivors v) :
    TreeLeafFamily V h v :=
  ⟨restoreTreeLeaf different data.1 data.2, restored_leaf_no_children different data.1 data.2⟩

theorem tree_leaf_merge_split {h v : V} (different : v ≠ h) (tree : TreeLeafFamily V h v) :
    treeLeafMerge different (treeLeafSplit different tree) = tree :=
  Subtype.ext (restore_pruned_tree tree.val different tree.property)

theorem tree_leaf_split_merge {h v : V} (different : v ≠ h)
    (data : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩ × Survivors v) :
    treeLeafSplit different (treeLeafMerge different data) = data := by
  apply Prod.ext
  · exact prune_restored_tree different data.1 data.2
  · apply Subtype.ext
    exact restored_tree_parent_removed different data.1 data.2

noncomputable def treeLeafLabels {h v : V} (different : v ≠ h) :
    LabelIso (TreeLeafFamily V h v)
      (RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩ × Survivors v) :=
  ⟨treeLeafSplit different, treeLeafMerge different,
    tree_leaf_merge_split different, tree_leaf_split_merge different⟩

noncomputable def treeSurvivorListing (vertices : FiniteListing V) (v : V) : FiniteListing (Survivors v) :=
  subtypeListing vertices (fun x => x ≠ v)

theorem tree_survivor_listing_length (vertices : FiniteListing V) (v : V) :
    (treeSurvivorListing vertices v).elements.length = vertices.elements.length - 1 := by
  change (allowedLoopListing vertices (fun x => x = v)).elements.length = _
  exact allowed_one_length vertices v

noncomputable def treeParentWeight {h : V} (vertices : FiniteListing V) (capacity : V → Nat)
    (tree : RootedParentTree V h) : Nat :=
  ((subtypeListing vertices (fun x => x ≠ h)).elements.map (fun x => capacity (tree.parent x.val))).prod

noncomputable def nonrootLeafSplit {h v : V} (different : v ≠ h) (x : {x : V // x ≠ h}) :
    Sum Unit {x : Survivors v // x ≠ (⟨h, Ne.symm different⟩ : Survivors v)} := by
  classical
  exact if removed : x.val = v then .inl () else
    .inr ⟨⟨x.val, removed⟩, fun same => x.property (congrArg Subtype.val same)⟩

def nonrootLeafMerge {h v : V} (different : v ≠ h) :
    Sum Unit {x : Survivors v // x ≠ (⟨h, Ne.symm different⟩ : Survivors v)} → {x : V // x ≠ h}
  | .inl _ => ⟨v, different⟩
  | .inr x => ⟨x.val.val, fun same => x.property (Subtype.ext same)⟩

noncomputable def nonrootLeafLabels {h v : V} (different : v ≠ h) :
    LabelIso {x : V // x ≠ h}
      (Sum Unit {x : Survivors v // x ≠ (⟨h, Ne.symm different⟩ : Survivors v)}) where
  forward := nonrootLeafSplit different
  backward := nonrootLeafMerge different
  left_inverse := by
    intro x
    classical
    by_cases removed : x.val = v
    · simp only [nonrootLeafSplit, dif_pos removed, nonrootLeafMerge]
      exact Subtype.ext removed.symm
    · simp only [nonrootLeafSplit, dif_neg removed, nonrootLeafMerge]
  right_inverse := by
    intro x
    classical
    cases x with
    | inl value => cases value; simp [nonrootLeafMerge, nonrootLeafSplit]
    | inr x => simp [nonrootLeafMerge, nonrootLeafSplit, x.val.property]

/-- Restoring one nonroot leaf contributes exactly its parent's source
capacity. No tree-count formula is assumed by this weight identity. -/
theorem restored_tree_parent_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {h v : V} (different : v ≠ h)
    (tree : RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩) (parent : Survivors v) :
    treeParentWeight vertices capacity (restoreTreeLeaf different tree parent) =
      capacity parent.val * treeParentWeight (treeSurvivorListing vertices v) (fun x => capacity x.val) tree := by
  let second := subtypeListing (treeSurvivorListing vertices v)
    (fun x => x ≠ (⟨h, Ne.symm different⟩ : Survivors v))
  let weight : Sum Unit {x : Survivors v // x ≠ (⟨h, Ne.symm different⟩ : Survivors v)} → Nat :=
    fun label => match label with
      | .inl _ => capacity parent.val
      | .inr x => capacity (tree.parent x.val).val
  have transported := weighted_product_relabel (subtypeListing vertices (fun x => x ≠ h))
    (sumListing unitListing second) (nonrootLeafLabels different)
    (fun x => capacity ((restoreTreeLeaf different tree parent).parent x.val)) weight (by
      intro x
      classical
      by_cases removed : x.val = v
      · change capacity (restoredTreeParent different tree parent x.val) = _
        rw [removed, restored_tree_parent_removed]
        simp only [nonrootLeafLabels, nonrootLeafSplit, dif_pos removed, weight]
      · change capacity (restoredTreeParent different tree parent x.val) = _
        rw [restored_tree_parent_surviving different tree parent ⟨x.val, removed⟩]
        simp only [nonrootLeafLabels, nonrootLeafSplit, dif_neg removed, weight])
  change treeParentWeight vertices capacity (restoreTreeLeaf different tree parent) = _ at transported
  rw [transported]
  simp only [sumListing, List.map_append, List.prod_append, List.map_map,
    unitListing, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
  rfl

theorem pruned_tree_parent_weight (vertices : FiniteListing V) (capacity : V → Nat)
    {h v : V} (tree : RootedParentTree V h) (different : v ≠ h)
    (leaf : ∀ w, ¬ TreeArc tree v w) :
    treeParentWeight vertices capacity tree = capacity (tree.parent v) *
      treeParentWeight (treeSurvivorListing vertices v) (fun x => capacity x.val)
        (pruneTreeLeaf tree different leaf) := by
  have weights := restored_tree_parent_weight vertices capacity different (pruneTreeLeaf tree different leaf)
    ⟨tree.parent v, tree_parent_ne tree different⟩
  rw [restore_pruned_tree] at weights
  exact weights

end ReducibleFlow.Formal


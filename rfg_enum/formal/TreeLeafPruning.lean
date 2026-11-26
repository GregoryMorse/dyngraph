module
public import EverywhereEdgeBound
public import ReturnComposition

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def doubledTree {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  TreeArc tree a b ∨ TreeArc tree b a

theorem doubled_tree_symmetric {h : V} (tree : RootedParentTree V h) :
    ∀ a b, doubledTree tree a b → doubledTree tree b a := fun _ _ edge => edge.symm

theorem doubled_tree_strong {h : V} (tree : RootedParentTree V h) : Strong (doubledTree tree) := by
  intro a b
  have first := reach_reverse (tree.flow a)
  exact reach_trans (reach_mono (fun _ _ edge => Or.inr edge) first)
    (reach_mono (fun _ _ edge => Or.inl edge) (tree.flow b))

theorem doubled_tree_loopless {h : V} (tree : RootedParentTree V h) : ∀ v, ¬ doubledTree tree v v := by
  intro v edge
  have self := edge.elim id id
  exact tree.acyclic v v self .refl

theorem nonroot_tree_leaf {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (nontrivial : ∃ v, v ≠ h) :
    ∃ v, v ≠ h ∧ ∀ w, ¬ TreeArc tree v w := by
  obtain ⟨v, different, source⟩ := finite_acyclic_source vertices complete
    (acyclic_reverse tree.acyclic) nontrivial
  exact ⟨v, different, fun w edge => source w edge.1 edge⟩

theorem reach_delete_sink {E : V → V → Prop} {v a b : V}
    (sink : ∀ w, ¬ E v w) (_start : a ≠ v) (last : b ≠ v) (path : Reach E a b) :
    Reach (deleteVertex E v) a b := by
  have helper : ∀ q, Reach E a q → q ≠ v → Reach (deleteVertex E v) a q := by
    intro q path
    induction path with
    | refl => exact fun _ => .refl
    | @tail p q _ edge ih =>
        intro notQ
        have notP : p ≠ v := fun same => sink q (same ▸ edge)
        exact .tail (ih notP) ⟨notP, notQ, edge⟩
  exact helper b path last

theorem tree_parent_survives_leaf {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) (x : Survivors v) : tree.parent x.val ≠ v := by
  intro same
  by_cases root : x.val = h
  · have parentRoot : tree.parent x.val = h := by rw [root, tree.root]
    exact different (same.symm.trans parentRoot)
  · exact leaf x.val ⟨root, same.symm⟩

def pruneTreeLeaf {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) :
    RootedParentTree (Survivors v) ⟨h, Ne.symm different⟩ where
  parent := fun x => ⟨tree.parent x.val, tree_parent_survives_leaf tree different leaf x⟩
  root := Subtype.ext tree.root
  acyclic := by
    have original : ∀ a b : Survivors v,
        (b ≠ ⟨h, Ne.symm different⟩ ∧
          a = ⟨tree.parent b.val, tree_parent_survives_leaf tree different leaf b⟩) →
        TreeArc tree a.val b.val := by
      intro a b edge
      exact ⟨fun same => edge.1 (Subtype.ext same), congrArg Subtype.val edge.2⟩
    intro a b edge path
    exact tree.acyclic a.val b.val (original a b edge)
      (reach_map Subtype.val original path)
  flow := by
    intro x
    have path := reach_delete_sink leaf (Ne.symm different) x.property (tree.flow x.val)
    have lifted := reach_subtype_lift (S := fun w => w ≠ v) (Ne.symm different) x.property path
    exact reach_mono (fun a b edge =>
      ⟨fun same => edge.1 (congrArg Subtype.val same), Subtype.ext edge.2⟩) lifted

theorem pruned_tree_arc_iff {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) (a b : Survivors v) :
    TreeArc (pruneTreeLeaf tree different leaf) a b ↔ TreeArc tree a.val b.val := by
  exact ⟨fun edge => ⟨fun same => edge.1 (Subtype.ext same), congrArg Subtype.val edge.2⟩,
    fun edge => ⟨fun same => edge.1 (congrArg Subtype.val same), Subtype.ext edge.2⟩⟩

theorem pruned_doubled_tree_iff {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) (a b : Survivors v) :
    doubledTree (pruneTreeLeaf tree different leaf) a b ↔ doubledTree tree a.val b.val :=
  or_congr (pruned_tree_arc_iff tree different leaf a b) (pruned_tree_arc_iff tree different leaf b a)

theorem tree_leaf_predecessor {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) :
    UniquePredecessor (doubledTree tree) (tree.parent v) v := by
  refine ⟨Or.inl ⟨different, rfl⟩, tree_parent_ne tree different, ?_⟩
  intro x edge
  rcases edge with parent | child
  · exact Or.inl parent.2
  · exact False.elim (leaf x child)

theorem tree_leaf_successor {h v : V} (tree : RootedParentTree V h)
    (leaf : ∀ w, ¬ TreeArc tree v w) : ∀ x, doubledTree tree v x → x = tree.parent v := by
  intro x edge
  rcases edge with child | parent
  · exact False.elim (leaf x child)
  · exact parent.2

/-- Adding only diagonal edges cannot change cycle-header reducibility.
The retained acyclic part and deleted reachability are transported explicitly. -/
theorem hu_supergraph_only_loops {E F : V → V → Prop} {root : V}
    (included : ∀ x y, E x y → F x y)
    (extra : ∀ x y, F x y → E x y ∨ x = y)
    (hu : HUreducible E root) : HUreducible F root := by
  obtain ⟨A, subset, acyclic, back⟩ := hu
  refine ⟨A, fun x y edge => included x y (subset x y edge), acyclic, ?_⟩
  intro x y edge missing
  rcases extra x y edge with old | same
  · have dom := back x y old missing
    rcases dom with same | same | impossible
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
    · right; right
      intro path
      apply impossible
      have route := reach_map_skipping id (F := deleteVertex E y) (fun a b step =>
        (extra a b step.2.2).elim (fun original => Or.inr ⟨step.1, step.2.1, original⟩) Or.inl) path
      exact route
  · subst y
    exact dominates_self F root x

theorem tree_leaf_contract_edge {h v : V} (tree : RootedParentTree V h)
    (different : v ≠ h) (leaf : ∀ w, ¬ TreeArc tree v w) {a b : Survivors v}
    (edge : contractRelation (doubledTree tree) (tree.parent v) v
      (tree_parent_ne tree different) a b) :
    doubledTree (pruneTreeLeaf tree different leaf) a b ∨ a = b := by
  classical
  obtain ⟨x, y, old, first, second⟩ := edge
  by_cases source : x = v
  · subst x
    have target := tree_leaf_successor tree leaf y old
    subst y
    have firstParent : a.val = tree.parent v := by
      simpa only [mergeMap_removed] using (congrArg Subtype.val first).symm
    have secondParent : b.val = tree.parent v := by
      simpa [mergeMap, tree_parent_ne tree different] using (congrArg Subtype.val second).symm
    exact Or.inr (Subtype.ext (firstParent.trans secondParent.symm))
  · by_cases target : y = v
    · subst y
      have origin := tree_leaf_successor tree leaf x (doubled_tree_symmetric tree x v old)
      subst x
      have firstParent : a.val = tree.parent v := by
        simpa [mergeMap, tree_parent_ne tree different] using (congrArg Subtype.val first).symm
      have secondParent : b.val = tree.parent v := by
        simpa only [mergeMap_removed] using (congrArg Subtype.val second).symm
      exact Or.inr (Subtype.ext (firstParent.trans secondParent.symm))
    · have firstVal : x = a.val := by simpa [mergeMap, source] using congrArg Subtype.val first
      have secondVal : y = b.val := by simpa [mergeMap, target] using congrArg Subtype.val second
      apply Or.inl
      apply (pruned_doubled_tree_iff tree different leaf a b).mpr
      exact firstVal ▸ secondVal ▸ old

end ReducibleFlow.Formal


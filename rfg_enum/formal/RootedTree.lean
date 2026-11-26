module
public import ConePartition

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A finite acyclic relation supports recursion towards its sources.
The finite list is a coverage witness, not a supplied recursion order. -/
theorem finite_acyclic_wellFounded {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (acyclic : Acyclic E) :
    WellFounded E := by
  constructor
  intro x
  apply Classical.byContradiction
  intro bad
  obtain ⟨v, nonaccessible, source⟩ := finite_acyclic_source
    (S := fun v => ¬ Acc E v) vertices complete acyclic ⟨x, bad⟩
  apply nonaccessible
  constructor
  intro p edge
  exact Classical.byContradiction (fun failed => source p failed edge)

/-- Independent tree data. No graph, domination, or reducibility premise
occurs in this definition. -/
structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h

def TreeArc {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  b ≠ h ∧ a = tree.parent b

def TreeChild {h : V} (tree : RootedParentTree V h) (p c : V) : Prop :=
  c ≠ h ∧ tree.parent c = p

def TreeCone {h : V} (tree : RootedParentTree V h) (x v : V) : Prop :=
  Reach (TreeArc tree) x v

theorem tree_parent_ne {h x : V} (tree : RootedParentTree V h) (different : x ≠ h) :
    tree.parent x ≠ x := by
  intro same
  exact tree.acyclic x x ⟨different, same.symm⟩ .refl

/-- In the tree relation itself, the prescribed parent is the nearest
strict dominator. This derives the existing tree-partition API without
assuming domination in the graph later reconstructed from the grammar. -/
def treeDominatorParents {h : V} (tree : RootedParentTree V h) :
    DominatorParents (TreeArc tree) h where
  parent := tree.parent
  root := tree.root
  strict := by
    intro v different
    exact ⟨unique_predecessor_dominates
      ⟨⟨different, rfl⟩, tree_parent_ne tree different,
        fun _ edge => Or.inl edge.2⟩ (Ne.symm different), tree_parent_ne tree different⟩
  nearest := by
    intro v different a av dom
    by_cases same : a = tree.parent v
    · exact same ▸ dominates_self (TreeArc tree) h a
    · exact dominates_of_avoiding_suffix dom (Ne.symm av)
        (reach_edge ⟨Ne.symm same, Ne.symm av, different, rfl⟩)

theorem tree_parent_arc {h : V} (tree : RootedParentTree V h) :
    ParentArc (treeDominatorParents tree) = TreeArc tree := rfl

theorem tree_child_iff {h p c : V} (tree : RootedParentTree V h) :
    DominatorChild (treeDominatorParents tree) p c ↔ TreeChild tree p c := Iff.rfl

theorem tree_cone_iff_domination {h x v : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices) :
    TreeCone tree x v ↔ Dominates (TreeArc tree) h x v :=
  (dominates_iff_parent_reach vertices complete tree.flow (treeDominatorParents tree)).symm

theorem tree_cone_antisymm {h a b : V} (tree : RootedParentTree V h)
    (first : TreeCone tree a b) (second : TreeCone tree b a) : a = b := by
  classical
  by_cases same : a = b
  · exact same
  · cases first with
    | refl => rfl
    | @tail p _ path edge =>
      exact False.elim (tree.acyclic p b edge (reach_trans second path))

theorem tree_cone_root_only {h x : V} (tree : RootedParentTree V h)
    (member : TreeCone tree x h) : x = h :=
  tree_cone_antisymm tree member (tree.flow x)

theorem tree_child_cone_subset {h p c v : V} (tree : RootedParentTree V h)
    (child : TreeChild tree p c) (member : TreeCone tree c v) : TreeCone tree p v :=
  reach_trans (reach_edge ⟨child.1, child.2.symm⟩) member

theorem tree_cone_parent {h p v : V} (tree : RootedParentTree V h)
    (member : TreeCone tree p v) (different : v ≠ p) :
    TreeCone tree p (tree.parent v) := by
  cases member with
  | refl => exact False.elim (different rfl)
  | @tail a _ path edge =>
    exact edge.2 ▸ path

theorem tree_child_cone_excludes_parent {h p c : V} (tree : RootedParentTree V h)
    (child : TreeChild tree p c) : ¬ TreeCone tree c p := by
  intro member
  exact tree_parent_ne tree child.1
    (child.2.trans (tree_cone_antisymm tree (reach_edge ⟨child.1, child.2.symm⟩) member))

theorem tree_sibling_cones_disjoint {h p c d v : V} (tree : RootedParentTree V h)
    (first : TreeChild tree p c) (second : TreeChild tree p d)
    (left : TreeCone tree c v) (right : TreeCone tree d v) : c = d :=
  sibling_cones_disjoint tree.flow (treeDominatorParents tree) first second
    (parent_reach_dominates (treeDominatorParents tree) left)
    (parent_reach_dominates (treeDominatorParents tree) right)

theorem tree_cone_child_partition {h p v : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices)
    (member : TreeCone tree p v) (different : v ≠ p) :
    ∃ c, TreeChild tree p c ∧ TreeCone tree c v ∧
      ∀ d, TreeChild tree p d → TreeCone tree d v → d = c := by
  obtain ⟨c, child, inside, unique⟩ := cone_child_partition vertices complete tree.flow
    (treeDominatorParents tree) (parent_reach_dominates (treeDominatorParents tree) member) different
  exact ⟨c, child, (tree_cone_iff_domination tree vertices complete).mpr inside,
    fun d hd hv => unique d hd (parent_reach_dominates (treeDominatorParents tree) hv)⟩

theorem tree_wellFounded {h : V} (tree : RootedParentTree V h)
    (vertices : List V) (complete : ∀ w, w ∈ vertices) : WellFounded (TreeArc tree) :=
  finite_acyclic_wellFounded vertices complete tree.acyclic

end ReducibleFlow.Formal


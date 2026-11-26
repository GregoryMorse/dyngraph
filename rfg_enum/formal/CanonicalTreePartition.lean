module
public import ChildConePartition
public import GraftGeometry

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def treeRootOwner {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (v : V) : V := by
  classical
  exact if root : v = h then h else
    (properToChildCone listing tree h ⟨v, tree.flow v, root⟩).fst.val

theorem tree_root_owner_root {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) :
    treeRootOwner listing tree h = h := by
  classical
  simp [treeRootOwner]

theorem tree_root_owner_spec {h v : V} (listing : FiniteListing V) (tree : RootedParentTree V h)
    (different : v ≠ h) :
    TreeChild tree h (treeRootOwner listing tree v) ∧ TreeCone tree (treeRootOwner listing tree v) v := by
  classical
  unfold treeRootOwner
  rw [dif_neg different]
  exact ⟨(properToChildCone listing tree h ⟨v, tree.flow v, different⟩).fst.property,
    (properToChildCone listing tree h ⟨v, tree.flow v, different⟩).snd.property⟩

theorem tree_root_owner_of_child {h c : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (child : TreeChild tree h c) : treeRootOwner listing tree c = c := by
  have spec := tree_root_owner_spec listing tree child.1
  exact tree_sibling_cones_disjoint tree spec.1 child spec.2 .refl

theorem tree_root_owner_idempotent {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) (v : V) :
    treeRootOwner listing tree (treeRootOwner listing tree v) = treeRootOwner listing tree v := by
  classical
  by_cases root : v = h
  · subst v
    rw [tree_root_owner_root]
    exact tree_root_owner_root listing tree
  · exact tree_root_owner_of_child listing tree (tree_root_owner_spec listing tree root).1

noncomputable def canonicalTreePartition {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) : PointedPartition V h where
  owner := treeRootOwner listing tree
  root := tree_root_owner_root listing tree
  noRoot := fun _ different => (tree_root_owner_spec listing tree different).1.1
  idempotent := tree_root_owner_idempotent listing tree

theorem pointed_partition_ext {h : V} {first second : PointedPartition V h}
    (owner : first.owner = second.owner) : first = second := by
  cases first
  cases second
  cases owner
  rfl

theorem canonical_partition_root_iff {h v : V} (listing : FiniteListing V) (tree : RootedParentTree V h) :
    (v ≠ h ∧ (canonicalTreePartition listing tree).owner v = v) ↔ TreeChild tree h v := by
  constructor
  · intro ⟨different, fixed⟩
    have child := (tree_root_owner_spec listing tree different).1
    exact fixed ▸ child
  · intro child
    exact ⟨child.1, tree_root_owner_of_child listing tree child⟩

theorem canonical_partition_fiber_iff {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h)
    (c : PartitionRoot (canonicalTreePartition listing tree)) (v : V) :
    (canonicalTreePartition listing tree).owner v = c.val ↔ TreeCone tree c.val v := by
  classical
  have cChild := (canonical_partition_root_iff listing tree).mp c.property
  constructor
  · intro member
    have notRoot : v ≠ h := partition_fiber_ne_root (canonicalTreePartition listing tree) c ⟨v, member⟩
    have spec := tree_root_owner_spec listing tree notRoot
    exact member ▸ spec.2
  · intro member
    have notRoot : v ≠ h := by
      intro same
      have oldRootCone : TreeCone tree c.val h := by simpa only [same] using member
      exact c.property.1 (tree_cone_root_only tree oldRootCone)
    have spec := tree_root_owner_spec listing tree notRoot
    exact tree_sibling_cones_disjoint tree spec.1 cChild spec.2 member

theorem canonical_graft_partition {h : V} (listing : FiniteListing V) (partition : PointedPartition V h)
    (trees : PartitionTrees partition) :
    canonicalTreePartition listing (graftPartitionTree partition trees) = partition := by
  classical
  apply pointed_partition_ext
  funext v
  by_cases root : v = h
  · subst v
    exact (tree_root_owner_root listing _).trans partition.root.symm
  · let key := partitionBlock partition v root
    have originalChild : TreeChild (graftPartitionTree partition trees) h key.val :=
      (graft_root_child_iff partition trees).mpr key.property
    have originalCone : TreeCone (graftPartitionTree partition trees) key.val v :=
      (graft_block_cone_iff partition trees key v).mpr rfl
    have canonical := tree_root_owner_spec listing (graftPartitionTree partition trees) root
    exact tree_sibling_cones_disjoint _ canonical.1 originalChild canonical.2 originalCone

end ReducibleFlow.Formal


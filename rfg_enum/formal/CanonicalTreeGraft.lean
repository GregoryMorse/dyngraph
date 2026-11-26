module
public import CanonicalDecorations

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem parent_tree_ext {h : V} {first second : RootedParentTree V h}
    (parent : first.parent = second.parent) : first = second := by
  cases first
  cases second
  cases parent
  rfl

theorem canonical_fiber_parent_nonroot {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (c : PartitionRoot (canonicalTreePartition listing tree))
    (v : PartitionFiber (canonicalTreePartition listing tree) c) (different : v.val ≠ c.val) :
    ((canonicalPartitionTrees listing tree c).parent v).val = tree.parent v.val := by
  change (subtreeParent tree c.val ((canonicalFiberLabels listing tree c).backward v)).val = _
  rw [subtree_parent_nonroot tree c.val _ different]
  rfl

theorem graft_canonical_parent {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) (v : V) :
    graftParent (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree) v =
      tree.parent v := by
  classical
  by_cases root : v = h
  · subst v
    exact (graft_parent_root _ _).trans tree.root.symm
  · by_cases entry : v = (canonicalTreePartition listing tree).owner v
    · have child := (tree_root_owner_spec listing tree root).1
      have original : tree.parent v = h := by
        exact (congrArg tree.parent entry).trans child.2
      unfold graftParent
      rw [dif_neg root, if_pos entry]
      exact original.symm
    · let key := partitionBlock (canonicalTreePartition listing tree) v root
      let label : PartitionFiber (canonicalTreePartition listing tree) key := ⟨v, rfl⟩
      have different : label ≠ partitionFiberRoot (canonicalTreePartition listing tree) key :=
        fun same => entry (congrArg Subtype.val same)
      exact (graft_parent_internal _ _ key label different).trans
        (canonical_fiber_parent_nonroot listing tree key label entry)

/-- Extracting all actual child-cone trees and grafting them back recovers
the original parent function, not just its ancestor relation. -/
theorem graft_canonical_tree {h : V} (listing : FiniteListing V)
    (tree : RootedParentTree V h) :
    graftPartitionTree (canonicalTreePartition listing tree) (canonicalPartitionTrees listing tree) = tree :=
  parent_tree_ext (funext (graft_canonical_parent listing tree))

theorem extracted_graft_tree_exact {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) :
    graftPartitionTree (extractDecoratedPartition listing inputs).partition
      (extractDecoratedPartition listing inputs).trees = tree :=
  graft_canonical_tree listing tree

end ReducibleFlow.Formal


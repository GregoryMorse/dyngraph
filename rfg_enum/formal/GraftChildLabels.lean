module
public import PartitionTreeGraft
public import SiblingAssembly
public import LabelIso

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem graft_parent_eq_root_iff {h v : V} (partition : PointedPartition V h)
    (trees : PartitionTrees partition) (different : v ≠ h) :
    graftParent partition trees v = h ↔ v = partition.owner v := by
  classical
  constructor
  · intro rootParent
    apply Classical.byContradiction
    intro notOwner
    let key := partitionBlock partition v different
    let label : PartitionFiber partition key := ⟨v, rfl⟩
    have labelNotRoot : label ≠ partitionFiberRoot partition key :=
      fun same => notOwner (congrArg Subtype.val same)
    have parentEq := graft_parent_internal partition trees key label labelNotRoot
    exact partition_fiber_ne_root partition key ((trees key).parent label) (parentEq.symm.trans rootParent)
  · intro ownerRoot
    unfold graftParent
    rw [dif_neg different, if_pos ownerRoot]

theorem graft_root_child_iff {h v : V} (partition : PointedPartition V h) (trees : PartitionTrees partition) :
    TreeChild (graftPartitionTree partition trees) h v ↔ v ≠ h ∧ partition.owner v = v := by
  constructor
  · intro child
    exact ⟨child.1, ((graft_parent_eq_root_iff partition trees child.1).mp child.2).symm⟩
  · intro ⟨different, ownerRoot⟩
    exact ⟨different, (graft_parent_eq_root_iff partition trees different).mpr ownerRoot.symm⟩

def graftRootChildLabels {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition) :
    LabelIso (PartitionRoot partition) (SiblingVertex (graftPartitionTree partition trees) h) where
  forward := fun root => ⟨root.val, (graft_root_child_iff partition trees).mpr root.property⟩
  backward := fun child => ⟨child.val, (graft_root_child_iff partition trees).mp child.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem graft_internal_child_iff {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (p v : PartitionFiber partition c) :
    TreeChild (graftPartitionTree partition trees) p.val v.val ↔ TreeChild (trees c) p v := by
  have arcs := graft_arc_internal_iff partition trees c p v
  exact ⟨fun child => (arcs.mp ⟨child.1, child.2.symm⟩).imp_right Eq.symm,
    fun child => (arcs.mpr ⟨child.1, child.2.symm⟩).imp_right Eq.symm⟩

def graftInternalChildLabels {h : V} (partition : PointedPartition V h) (trees : PartitionTrees partition)
    (c : PartitionRoot partition) (p : PartitionFiber partition c) :
    LabelIso (SiblingVertex (trees c) p) (SiblingVertex (graftPartitionTree partition trees) p.val) where
  forward := fun child => ⟨child.val.val, (graft_internal_child_iff partition trees c p child.val).mpr child.property⟩
  backward := fun child =>
    let ownerEq := graft_edge_preserves_owner partition trees
      (show GraftArc partition trees p.val child.val from ⟨child.property.1, child.property.2.symm⟩)
      (partition_fiber_ne_root partition c p)
    let target : PartitionFiber partition c := ⟨child.val, ownerEq.symm.trans p.property⟩
    ⟨target, (graft_internal_child_iff partition trees c p target).mp child.property⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

end ReducibleFlow.Formal


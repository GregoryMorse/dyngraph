module
public import RootedTree

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- A pointed partition of the labels other than h, represented canonically
by its block-root map rather than arbitrary block identifiers. -/
structure PointedPartition (V : Type u) (h : V) where
  owner : V → V
  root : owner h = h
  noRoot : ∀ v, v ≠ h → owner v ≠ h
  idempotent : ∀ v, owner (owner v) = owner v

abbrev PartitionRoot {h : V} (partition : PointedPartition V h) :=
  {c // c ≠ h ∧ partition.owner c = c}

abbrev PartitionFiber {h : V} (partition : PointedPartition V h) (c : PartitionRoot partition) :=
  {v // partition.owner v = c.val}

def partitionFiberRoot {h : V} (partition : PointedPartition V h) (c : PartitionRoot partition) :
    PartitionFiber partition c := ⟨c.val, c.property.2⟩

def partitionBlock {h : V} (partition : PointedPartition V h) (v : V) (different : v ≠ h) :
    PartitionRoot partition := ⟨partition.owner v, partition.noRoot v different, partition.idempotent v⟩

theorem partition_fiber_ne_root {h : V} (partition : PointedPartition V h)
    (c : PartitionRoot partition) (v : PartitionFiber partition c) : v.val ≠ h := by
  intro same
  have ownerRoot : partition.owner h = c.val := by simpa only [same] using v.property
  exact c.property.1 (ownerRoot.symm.trans partition.root)

theorem partition_block_fiber {h : V} (partition : PointedPartition V h)
    (c : PartitionRoot partition) (v : PartitionFiber partition c) :
    partitionBlock partition v.val (partition_fiber_ne_root partition c v) = c :=
  Subtype.ext v.property

theorem partition_roots_unique {h : V} (partition : PointedPartition V h)
    (c d : PartitionRoot partition) (v : V)
    (first : partition.owner v = c.val) (second : partition.owner v = d.val) : c = d :=
  Subtype.ext (first.symm.trans second)

def PartitionTrees {h : V} (partition : PointedPartition V h) :=
  ∀ c : PartitionRoot partition, RootedParentTree (PartitionFiber partition c) (partitionFiberRoot partition c)

end ReducibleFlow.Formal


module
public import CanonicalTreePartition
public import SubtreeDecoration
public import TreeRelabeling
public import DecoratedPartitionGraft

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def canonicalFiberLabels {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h)
    (c : PartitionRoot (canonicalTreePartition listing tree)) :
    LabelIso (SubtreeVertex tree c.val) (PartitionFiber (canonicalTreePartition listing tree) c) where
  forward := fun v => ⟨v.val, (canonical_partition_fiber_iff listing tree c v.val).mpr v.property⟩
  backward := fun v => ⟨v.val, (canonical_partition_fiber_iff listing tree c v.val).mp v.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

noncomputable def canonicalPartitionTrees {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) :
    PartitionTrees (canonicalTreePartition listing tree) := fun c =>
  transportParentTree (canonicalFiberLabels listing tree c) (restrictParentTree tree c.val)

noncomputable def canonicalPartitionCone {h : V} (listing : FiniteListing V) {tree : RootedParentTree V h}
    (inputs : TreeLocalData tree) (c : PartitionRoot (canonicalTreePartition listing tree)) :
    ConeTreeLocalData (canonicalPartitionTrees listing tree c) :=
  transportConeLocals (canonicalFiberLabels listing tree c) (restrictConeLocals inputs c.property.1)

def canonicalRootChildLabels {h : V} (listing : FiniteListing V) (tree : RootedParentTree V h) :
    LabelIso (PartitionRoot (canonicalTreePartition listing tree)) (SiblingVertex tree h) where
  forward := fun c => ⟨c.val, (canonical_partition_root_iff listing tree).mp c.property⟩
  backward := fun c => ⟨c.val, (canonical_partition_root_iff listing tree).mpr c.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

/-- Extraction chooses the canonical child-cone partition and transports each
entire decorated cone, retaining its root bit and all internal relation cells. -/
noncomputable def extractDecoratedPartition {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) : DecoratedPartition V h where
  partition := canonicalTreePartition listing tree
  trees := canonicalPartitionTrees listing tree
  cones := canonicalPartitionCone listing inputs
  top := transportFocusAssembly (canonicalRootChildLabels listing tree).symm (inputs.assemblies h)

theorem extracted_decorated_owner_exact {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) :
    (extractDecoratedPartition listing inputs).partition.owner = treeRootOwner listing tree := rfl

theorem extracted_top_cell_roundtrip {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree) :
    transportFocusAssembly (canonicalRootChildLabels listing tree)
      (extractDecoratedPartition listing inputs).top = inputs.assemblies h :=
  focus_assembly_transport_roundtrip (canonicalRootChildLabels listing tree).symm _

theorem extracted_cone_escape_exact {h : V} (listing : FiniteListing V)
    {tree : RootedParentTree V h} (inputs : TreeLocalData tree)
    (c : PartitionRoot (canonicalTreePartition listing tree))
    (v : PartitionFiber (canonicalTreePartition listing tree) c) :
    (canonicalPartitionCone listing inputs c).escape v = inputs.escape v.val := rfl

end ReducibleFlow.Formal


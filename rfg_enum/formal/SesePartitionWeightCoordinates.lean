module
public import SeseIndependentProductCounts
public import WeightedBlockNumbers

@[expose] public section

/-! Exact label coordinates connecting the SESE product to the existing
anchored pointed-partition weights. The root atom is excluded exactly once. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def seseProperPartitionRootLabels {h : V} (partition : PointedPartition V h) :
    LabelIso (SeseProperPartitionAtom partition) (PartitionRoot partition) where
  forward := fun q => ⟨q.val.val,
    (fun same => q.property (Subtype.ext (same.trans partition.root.symm))), q.val.property⟩
  backward := fun root => ⟨⟨root.val, root.property.2⟩,
    (fun same => root.property.1 ((congrArg Subtype.val same).trans partition.root))⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

def sesePartitionRootFiberLabels {h : V} (partition : PointedPartition V h)
    (q : SeseProperPartitionAtom partition) :
    LabelIso (SesePartitionFiber partition q.val)
      (PartitionFiber partition ((seseProperPartitionRootLabels partition).forward q)) where
  forward := fun x => ⟨x.val, congrArg Subtype.val x.property⟩
  backward := fun x => ⟨x.val, Subtype.ext x.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

theorem sese_proper_partition_root_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    (seseProperPartitionAtomListing vertices partition).elements.length =
      partitionBlockCount vertices partition :=
  bijection_listing_length (seseProperPartitionAtomListing vertices partition)
    (partitionRootListing vertices partition) (seseProperPartitionRootLabels partition).forward
    (seseProperPartitionRootLabels partition).backward
    (seseProperPartitionRootLabels partition).left_inverse (seseProperPartitionRootLabels partition).right_inverse

theorem sese_partition_atom_count (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    (sesePartitionAtomListing vertices partition).elements.length - 1 =
      partitionBlockCount vertices partition := by
  have deleted := allowed_one_length (sesePartitionAtomListing vertices partition) (sesePartitionLabel partition h)
  change (seseProperPartitionAtomListing vertices partition).elements.length = _ at deleted
  exact deleted.symm.trans (sese_proper_partition_root_count vertices partition)

theorem sese_partition_root_fiber_size (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) (q : SeseProperPartitionAtom partition) :
    (sesePartitionFiberListing vertices partition q.val).elements.length =
      (partitionFiberListing vertices partition ((seseProperPartitionRootLabels partition).forward q)).elements.length :=
  bijection_listing_length (sesePartitionFiberListing vertices partition q.val)
    (partitionFiberListing vertices partition ((seseProperPartitionRootLabels partition).forward q))
    (sesePartitionRootFiberLabels partition q).forward (sesePartitionRootFiberLabels partition q).backward
    (sesePartitionRootFiberLabels partition q).left_inverse (sesePartitionRootFiberLabels partition q).right_inverse

theorem sese_partition_product_weight_coordinates (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) :
    sesePartitionProductWeight vertices partition =
      FlatNumber (partitionBlockCount vertices partition) * blockWeight SeseFixedHeaderNumber vertices partition := by
  unfold sesePartitionProductWeight
  rw [sese_partition_atom_count]
  apply congrArg (fun value => FlatNumber (partitionBlockCount vertices partition) * value)
  exact weighted_product_relabel (seseProperPartitionAtomListing vertices partition)
    (partitionRootListing vertices partition) (seseProperPartitionRootLabels partition)
    (fun q => SeseFixedHeaderNumber (sesePartitionFiberListing vertices partition q.val).elements.length)
    (fun root => SeseFixedHeaderNumber (partitionFiberListing vertices partition root).elements.length)
    (fun q => congrArg SeseFixedHeaderNumber (sese_partition_root_fiber_size vertices partition q))

end ReducibleFlow.Formal


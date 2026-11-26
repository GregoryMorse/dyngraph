module
public import AnchoredConeCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def transportPointedPartition {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) : PointedPartition W j where
  owner := fun v => iso.forward (partition.owner (iso.backward v))
  root := by rw [label_iso_backward_root iso roots, partition.root, roots]
  noRoot := by
    intro v different same
    have originalRoot := (congrArg iso.backward same).trans (label_iso_backward_root iso roots)
    have originalDifferent : iso.backward v ≠ h := fun wrong =>
      different ((iso.right_inverse v).symm.trans ((congrArg iso.forward wrong).trans roots))
    exact partition.noRoot (iso.backward v) originalDifferent
      ((iso.left_inverse _).symm.trans originalRoot)
  idempotent := fun v => by rw [iso.left_inverse, partition.idempotent]

theorem transport_pointed_partition_roundtrip {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) :
    transportPointedPartition iso.symm (label_iso_backward_root iso roots)
      (transportPointedPartition iso roots partition) = partition := by
  apply pointed_partition_ext
  funext v
  change iso.backward (iso.forward (partition.owner (iso.backward (iso.forward v)))) = partition.owner v
  rw [iso.left_inverse, iso.left_inverse]

def pointedPartitionLabels {h : V} {j : W} (iso : LabelIso V W) (roots : iso.forward h = j) :
    LabelIso (PointedPartition V h) (PointedPartition W j) where
  forward := transportPointedPartition iso roots
  backward := transportPointedPartition iso.symm (label_iso_backward_root iso roots)
  left_inverse := transport_pointed_partition_roundtrip iso roots
  right_inverse := fun partition => transport_pointed_partition_roundtrip iso.symm
    (label_iso_backward_root iso roots) partition

def transportedPartitionRoot {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) (c : PartitionRoot partition) :
    PartitionRoot (transportPointedPartition iso roots partition) :=
  ⟨iso.forward c.val,
    fun wrong => c.property.1 (label_iso_injective iso (wrong.trans roots.symm)),
    by change iso.forward (partition.owner (iso.backward (iso.forward c.val))) = iso.forward c.val
       rw [iso.left_inverse, c.property.2]⟩

def originalPartitionRoot {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h)
    (c : PartitionRoot (transportPointedPartition iso roots partition)) : PartitionRoot partition :=
  ⟨iso.backward c.val,
    fun wrong => c.property.1 ((iso.right_inverse c.val).symm.trans ((congrArg iso.forward wrong).trans roots)),
    by have projected := congrArg iso.backward c.property.2
       change iso.backward (iso.forward (partition.owner (iso.backward c.val))) = iso.backward c.val at projected
       exact (iso.left_inverse _).symm.trans projected⟩

def partitionRootLabels {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) :
    LabelIso (PartitionRoot partition) (PartitionRoot (transportPointedPartition iso roots partition)) where
  forward := transportedPartitionRoot iso roots partition
  backward := originalPartitionRoot iso roots partition
  left_inverse := fun c => Subtype.ext (iso.left_inverse c.val)
  right_inverse := fun c => Subtype.ext (iso.right_inverse c.val)

def partitionFiberLabels {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) (c : PartitionRoot partition) :
    LabelIso (PartitionFiber partition c)
      (PartitionFiber (transportPointedPartition iso roots partition) (transportedPartitionRoot iso roots partition c)) where
  forward := fun v => ⟨iso.forward v.val, by
    change iso.forward (partition.owner (iso.backward (iso.forward v.val))) = iso.forward c.val
    rw [iso.left_inverse, v.property]⟩
  backward := fun v => ⟨iso.backward v.val, by
    have projected := congrArg iso.backward v.property
    change iso.backward (iso.forward (partition.owner (iso.backward v.val))) = iso.backward (iso.forward c.val) at projected
    simpa only [iso.left_inverse] using projected⟩
  left_inverse := fun v => Subtype.ext (iso.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (iso.right_inverse v.val)

theorem transported_partition_fiber_root {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) (c : PartitionRoot partition) :
    (partitionFiberLabels iso roots partition c).forward (partitionFiberRoot partition c) =
      partitionFiberRoot (transportPointedPartition iso roots partition)
        (transportedPartitionRoot iso roots partition c) := Subtype.ext rfl

theorem partition_block_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j)
    (partition : PointedPartition V h) :
    partitionBlockCount source partition =
      partitionBlockCount target (transportPointedPartition iso roots partition) :=
  bijection_listing_length (partitionRootListing source partition)
    (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionRootLabels iso roots partition).forward (partitionRootLabels iso roots partition).backward
    (partitionRootLabels iso roots partition).left_inverse (partitionRootLabels iso roots partition).right_inverse

theorem partition_layer_weight_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j)
    (partition : PointedPartition V h) :
    partitionLayerWeight source partition =
      partitionLayerWeight target (transportPointedPartition iso roots partition) :=
  weighted_product_relabel (partitionRootListing source partition)
    (partitionRootListing target (transportPointedPartition iso roots partition))
    (partitionRootLabels iso roots partition)
    (fun c => finiteCardinality ⟨rootedConeDataListing (partitionFiberListing source partition c) (partitionFiberRoot partition c)⟩)
    (fun c => finiteCardinality ⟨rootedConeDataListing
      (partitionFiberListing target (transportPointedPartition iso roots partition) c)
      (partitionFiberRoot (transportPointedPartition iso roots partition) c)⟩)
    (fun c => rooted_cone_count_relabel (partitionFiberListing source partition c)
      (partitionFiberListing target (transportPointedPartition iso roots partition)
        (transportedPartitionRoot iso roots partition c))
      (partitionFiberLabels iso roots partition c) (transported_partition_fiber_root iso roots partition c))

/-- The block-layer counts, including the exactly-k condition, depend
only on the cardinality of the label set, not on its labels or root. -/
theorem cone_layer_block_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing source h k⟩ =
      finiteCardinality ⟨coneLayerBlockListing target j k⟩ := by
  classical
  rw [cone_layer_block_weighted_count, cone_layer_block_weighted_count]
  apply weighted_sum_relabel (pointedPartitionListing source h) (pointedPartitionListing target j)
    (pointedPartitionLabels iso roots)
  intro partition
  rw [partition_block_count_relabel source target iso roots partition,
    partition_layer_weight_relabel source target iso roots partition]
  rfl

theorem cone_layer_block_count_equal_size {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (same : source.elements.length = target.elements.length) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing source h k⟩ =
      finiteCardinality ⟨coneLayerBlockListing target j k⟩ :=
  cone_layer_block_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same) k

theorem cone_layer_block_count_by_size (listing : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing listing h k⟩ = ConeBlockNumber (listing.elements.length - 1) k := by
  have positive := finite_listing_positive listing h
  exact cone_layer_block_count_equal_size listing (finListing (listing.elements.length - 1 + 1))
    (by rw [fin_listing_length]; omega) k

end ReducibleFlow.Formal


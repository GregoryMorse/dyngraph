module
public import HeaderGraphRelabeling
public import AcyclicRegionAssemblies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def partitionNonrootLabels {h : V} {j : W} (iso : LabelIso V W) (roots : iso.forward h = j) :
    LabelIso {v : V // v ≠ h} {v : W // v ≠ j} where
  forward := fun v => ⟨iso.forward v.val, fun same => v.property (label_iso_injective iso (same.trans roots.symm))⟩
  backward := fun v => ⟨iso.backward v.val, fun same =>
    v.property ((iso.right_inverse v.val).symm.trans ((congrArg iso.forward same).trans roots))⟩
  left_inverse := fun v => Subtype.ext (iso.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (iso.right_inverse v.val)

theorem partition_header_owner_relabel {h : V} {j : W} (iso : LabelIso V W)
    (roots : iso.forward h = j) (partition : PointedPartition V h) (tail : {v : V // v ≠ h}) :
    (partitionRootLabels iso roots partition).forward (regionAssemblyHeaderOwner partition tail) =
      regionAssemblyHeaderOwner (transportPointedPartition iso roots partition)
        ((partitionNonrootLabels iso roots).forward tail) := by
  apply Subtype.ext
  change iso.forward (partition.owner tail.val) = iso.forward (partition.owner (iso.backward (iso.forward tail.val)))
  rw [iso.left_inverse]

theorem partition_acyclic_header_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) (partition : PointedPartition V h) :
    finiteCardinality ⟨acyclicHeaderGraphListing (subtypeListing source (fun v => v ≠ h))
      (partitionRootListing source partition) (regionAssemblyHeaderOwner partition)⟩ =
        finiteCardinality ⟨acyclicHeaderGraphListing (subtypeListing target (fun v => v ≠ j))
          (partitionRootListing target (transportPointedPartition iso roots partition))
          (regionAssemblyHeaderOwner (transportPointedPartition iso roots partition))⟩ :=
  acyclic_header_graph_count_relabel
    (subtypeListing source (fun v => v ≠ h)) (subtypeListing target (fun v => v ≠ j))
    (partitionRootListing source partition)
    (partitionRootListing target (transportPointedPartition iso roots partition)) (partitionNonrootLabels iso roots)
    (partitionRootLabels iso roots partition) _ _ (partition_header_owner_relabel iso roots partition)

theorem partition_region_assembly_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionRegionAssemblyListing source partition⟩ =
      finiteCardinality ⟨partitionRegionAssemblyListing target (transportPointedPartition iso roots partition)⟩ := by
  rw [partition_region_assembly_count source partition,
    partition_region_assembly_count target (transportPointedPartition iso roots partition),
    block_weight_relabel StrongRootNumber source target iso roots partition,
    partition_acyclic_header_count_relabel source target iso roots partition]

theorem region_acyclic_assembly_partition_sum (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ =
      ((pointedPartitionListing vertices h).elements.map (fun partition =>
        if partitionBlockCount vertices partition = k then
          finiteCardinality ⟨partitionRegionAssemblyListing vertices partition⟩ else 0)).sum := by
  classical
  have counted := cardinality_sigma (selectedPartitionListing vertices h k)
    (fun partition => ⟨partitionRegionAssemblyListing vertices partition.val⟩)
    ⟨regionAcyclicAssemblyListing vertices h k⟩
  exact counted.trans (weighted_subtype_sum (pointedPartitionListing vertices h)
    (fun partition => partitionBlockCount vertices partition = k)
    (fun partition => finiteCardinality ⟨partitionRegionAssemblyListing vertices partition⟩))

theorem region_acyclic_assembly_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) (k : Nat) :
    finiteCardinality ⟨regionAcyclicAssemblyListing source h k⟩ =
      finiteCardinality ⟨regionAcyclicAssemblyListing target j k⟩ := by
  classical
  rw [region_acyclic_assembly_partition_sum source h k, region_acyclic_assembly_partition_sum target j k]
  apply weighted_sum_relabel (pointedPartitionListing source h) (pointedPartitionListing target j)
    (pointedPartitionLabels iso roots)
  intro partition
  rw [partition_block_count_relabel source target iso roots partition,
    partition_region_assembly_count_relabel source target iso roots partition]
  rfl

theorem region_acyclic_assembly_count_by_size (vertices : FiniteListing V) (h : V) (k : Nat) :
    finiteCardinality ⟨regionAcyclicAssemblyListing vertices h k⟩ =
      RegionAcyclicAssemblyNumber (vertices.elements.length - 1) k := by
  have positive := finite_listing_positive vertices h
  let target := finListing (vertices.elements.length - 1 + 1)
  have size : vertices.elements.length = target.elements.length := by rw [fin_listing_length]; omega
  exact region_acyclic_assembly_count_relabel vertices target
    (equalSizeRootedLabelIso vertices target size h ⟨0, Nat.zero_lt_succ _⟩)
    (equal_size_rooted_labels vertices target size) k

end ReducibleFlow.Formal


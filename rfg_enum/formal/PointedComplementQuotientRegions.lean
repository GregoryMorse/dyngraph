module
public import EquivariantPointedQuotientPartitions
public import PointedRegionTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def pointedQuotientBlockFiberLabels {h : V} (partition : PointedPartition V h)
    (block : Quotient (pointedComplementSetoid partition)) :
    LabelIso (PartitionFiber partition ((pointedPartitionQuotientHeaderLabels partition).backward block))
      (PartitionBlock (pointedComplementSetoid partition) block) where
  forward vertex :=
    let c := (pointedPartitionQuotientHeaderLabels partition).backward block
    ⟨⟨vertex.val, partition_fiber_ne_root partition c vertex⟩,
      ((pointed_complement_quotient_eq_iff partition _ ⟨c.val, c.property.1⟩).mpr
        (vertex.property.trans c.property.2.symm)).trans
        ((pointedPartitionQuotientHeaderLabels partition).right_inverse block)⟩
  backward vertex :=
    let c := (pointedPartitionQuotientHeaderLabels partition).backward block
    ⟨vertex.val.val,
      ((pointed_complement_quotient_eq_iff partition vertex.val ⟨c.val, c.property.1⟩).mp
        (vertex.property.trans ((pointedPartitionQuotientHeaderLabels partition).right_inverse block).symm)).trans
        c.property.2⟩
  left_inverse _vertex := Subtype.ext rfl
  right_inverse _vertex := Subtype.ext (Subtype.ext rfl)

def pointedQuotientBlockHeader {h : V} (partition : PointedPartition V h)
    (block : Quotient (pointedComplementSetoid partition)) : PartitionBlock (pointedComplementSetoid partition) block :=
  let c := (pointedPartitionQuotientHeaderLabels partition).backward block
  ⟨⟨c.val, c.property.1⟩, (pointedPartitionQuotientHeaderLabels partition).right_inverse block⟩

theorem pointed_quotient_block_fiber_root {h : V} (partition : PointedPartition V h)
    (block : Quotient (pointedComplementSetoid partition)) :
    (pointedQuotientBlockFiberLabels partition block).forward
      (partitionFiberRoot partition ((pointedPartitionQuotientHeaderLabels partition).backward block)) =
      pointedQuotientBlockHeader partition block :=
  Subtype.ext (Subtype.ext rfl)

noncomputable def pointedComplementRegionFamily {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (block : Quotient (pointedComplementSetoid partition)) : PointedRegion (PartitionBlock (pointedComplementSetoid partition) block) :=
  ⟨pointedQuotientBlockHeader partition block,
    transportStrongRootedGraph (pointedQuotientBlockFiberLabels partition block)
      (partitionBlockListing (subtypeListing vertices (fun v => v ≠ h)) (pointedComplementSetoid partition) block)
      (pointed_quotient_block_fiber_root partition block)
      (regions ((pointedPartitionQuotientHeaderLabels partition).backward block))⟩

theorem pointed_complement_region_edge_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (block : Quotient (pointedComplementSetoid partition))
    (first second : PartitionBlock (pointedComplementSetoid partition) block) :
    (pointedComplementRegionFamily vertices partition regions block).snd.val first second ↔
      sourcePoolAssemblyRelation partition regions graph first.val.val second.val.val :=
  (source_pool_assembly_local_iff partition regions graph
    ((pointedPartitionQuotientHeaderLabels partition).backward block)
    ((pointedQuotientBlockFiberLabels partition block).backward first)
    ((pointedQuotientBlockFiberLabels partition block).backward second)).symm

end ReducibleFlow.Formal


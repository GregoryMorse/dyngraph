module
public import PointedComplementQuotientRegions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def pointedHeaderQuotientFiberLabels {h : V} (partition : PointedPartition V h)
    (c : PartitionRoot partition) :
    LabelIso (PartitionFiber partition c)
      (PartitionBlock (pointedComplementSetoid partition) ((pointedPartitionQuotientHeaderLabels partition).forward c)) where
  forward v := ⟨⟨v.val, partition_fiber_ne_root partition c v⟩,
    (pointed_complement_quotient_eq_iff partition _ ⟨c.val, c.property.1⟩).mpr
      (v.property.trans c.property.2.symm)⟩
  backward v := ⟨v.val.val,
    ((pointed_complement_quotient_eq_iff partition v.val ⟨c.val, c.property.1⟩).mp v.property).trans c.property.2⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext (Subtype.ext rfl)

theorem pointed_header_quotient_root_backward {h : V} (partition : PointedPartition V h)
    (c : PartitionRoot partition) :
    (pointedHeaderQuotientFiberLabels partition c).backward
      (pointedQuotientBlockHeader partition ((pointedPartitionQuotientHeaderLabels partition).forward c)) =
        partitionFiberRoot partition c := by
  apply Subtype.ext
  change ((pointedPartitionQuotientHeaderLabels partition).backward
    ((pointedPartitionQuotientHeaderLabels partition).forward c)).val = c.val
  exact congrArg (fun root : PartitionRoot partition => root.val)
    ((pointedPartitionQuotientHeaderLabels partition).left_inverse c)

abbrev CanonicalPointedComplementRegions {h : V} (partition : PointedPartition V h) :=
  {regions : ∀ block : Quotient (pointedComplementSetoid partition),
      PointedRegion (PartitionBlock (pointedComplementSetoid partition) block) //
    ∀ block, (regions block).fst = pointedQuotientBlockHeader partition block}

noncomputable def canonicalPointedComplementRegions {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition) :
    CanonicalPointedComplementRegions partition :=
  ⟨pointedComplementRegionFamily vertices partition regions, fun _ => rfl⟩

noncomputable def recoverPointedComplementRegions {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : CanonicalPointedComplementRegions partition) : PartitionRegions partition :=
  fun c => transportStrongRootedGraph (pointedHeaderQuotientFiberLabels partition c).symm
    (partitionFiberListing vertices partition c)
    ((congrArg (pointedHeaderQuotientFiberLabels partition c).backward
      (regions.property ((pointedPartitionQuotientHeaderLabels partition).forward c))).trans
        (pointed_header_quotient_root_backward partition c))
    (regions.val ((pointedPartitionQuotientHeaderLabels partition).forward c)).snd

theorem partition_region_edge_reindex {h : V} (partition : PointedPartition V h)
    (regions : PartitionRegions partition) {c d : PartitionRoot partition} (same : c = d)
    (first second : PartitionFiber partition c) (nextFirst nextSecond : PartitionFiber partition d)
    (firstValues : first.val = nextFirst.val) (secondValues : second.val = nextSecond.val) :
    (regions c).val first second ↔ (regions d).val nextFirst nextSecond := by
  cases same
  have firstEq : first = nextFirst := Subtype.ext firstValues
  have secondEq : second = nextSecond := Subtype.ext secondValues
  cases firstEq
  cases secondEq
  exact Iff.rfl

theorem quotient_region_edge_reindex {h : V} (partition : PointedPartition V h)
    (regions : ∀ block : Quotient (pointedComplementSetoid partition),
      PointedRegion (PartitionBlock (pointedComplementSetoid partition) block))
    {a b : Quotient (pointedComplementSetoid partition)} (same : a = b)
    (first second : PartitionBlock (pointedComplementSetoid partition) a)
    (nextFirst nextSecond : PartitionBlock (pointedComplementSetoid partition) b)
    (firstValues : first.val.val = nextFirst.val.val) (secondValues : second.val.val = nextSecond.val.val) :
    (regions a).snd.val first second ↔ (regions b).snd.val nextFirst nextSecond := by
  cases same
  have firstEq : first = nextFirst := Subtype.ext (Subtype.ext firstValues)
  have secondEq : second = nextSecond := Subtype.ext (Subtype.ext secondValues)
  cases firstEq
  cases secondEq
  exact Iff.rfl

theorem recover_canonical_pointed_complement_regions {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition) :
    recoverPointedComplementRegions vertices partition (canonicalPointedComplementRegions vertices partition regions) = regions := by
  funext c
  apply Subtype.ext
  funext first second
  apply propext
  exact partition_region_edge_reindex partition regions
    ((pointedPartitionQuotientHeaderLabels partition).left_inverse c) _ _ first second rfl rfl

theorem canonical_recover_pointed_complement_regions {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : CanonicalPointedComplementRegions partition) :
    canonicalPointedComplementRegions vertices partition (recoverPointedComplementRegions vertices partition regions) = regions := by
  apply Subtype.ext
  funext block
  apply pointed_region_ext (regions.property block).symm
  funext first second
  apply propext
  exact quotient_region_edge_reindex partition regions.val
    ((pointedPartitionQuotientHeaderLabels partition).right_inverse block) _ _ first second rfl rfl

noncomputable def pointedComplementRegionLabels {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) :
    LabelIso (PartitionRegions partition) (CanonicalPointedComplementRegions partition) where
  forward := canonicalPointedComplementRegions vertices partition
  backward := recoverPointedComplementRegions vertices partition
  left_inverse := recover_canonical_pointed_complement_regions vertices partition
  right_inverse := canonical_recover_pointed_complement_regions vertices partition

end ReducibleFlow.Formal


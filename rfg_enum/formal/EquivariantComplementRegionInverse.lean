module
public import PointedComplementRegionInverse
public import EquivariantPointedQuotientRegions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem equivariant_quotient_region_edges (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (regions : EquivariantPartitionRegionFamily vertices partition)
    (block : Quotient partition.val) (first second : PartitionBlock partition.val block) :
    (regions.val block).snd.val first second ↔
      (regions.val ((equivariantPartitionBlockPermutation partition).forward block)).snd.val
        ((equivariantPartitionFiberStep partition block).forward first)
        ((equivariantPartitionFiberStep partition block).forward second) := by
  let step := equivariantPartitionFiberStep partition block
  have edges := congrArg (fun region : PointedRegion
    (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward block)) => region.snd.val)
    (regions.property block)
  have atForward := congrFun (congrFun edges (step.forward first)) (step.forward second)
  change (regions.val block).snd.val (step.backward (step.forward first)) (step.backward (step.forward second)) =
    (regions.val ((equivariantPartitionBlockPermutation partition).forward block)).snd.val
      (step.forward first) (step.forward second) at atForward
  rw [step.left_inverse, step.left_inverse] at atForward
  exact Iff.of_eq atForward

theorem pointed_complement_regions_invariant_iff {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) (regions : PartitionRegions partition.val) :
    (∀ block, equivariantPartitionRegionStep (subtypeListing vertices (fun v => v ≠ h))
      (equivariantPointedComplementPartition permutation fixed partition) block
      (pointedComplementRegionFamily vertices partition.val regions block) =
        pointedComplementRegionFamily vertices partition.val regions
          ((equivariantPartitionBlockPermutation
            (equivariantPointedComplementPartition permutation fixed partition)).forward block)) ↔
    PointedPartitionRegionsInvariant partition.val permutation fixed partition.property regions := by
  constructor
  · intro invariant c first second
    let block := (pointedPartitionQuotientHeaderLabels partition.val).forward c
    let labels := pointedHeaderQuotientFiberLabels partition.val c
    let quotientPartition := equivariantPointedComplementPartition permutation fixed partition
    let step := equivariantPartitionFiberStep quotientPartition block
    let graph := pointedComplementLocalHeaderGraph partition.val
    have preserved := equivariant_quotient_region_edges
      (subtypeListing vertices (fun v => v ≠ h)) quotientPartition
      ⟨pointedComplementRegionFamily vertices partition.val regions, invariant⟩ block
      (labels.forward first) (labels.forward second)
    have before := pointed_complement_region_edge_iff vertices partition.val regions graph block
      (labels.forward first) (labels.forward second)
    have after := pointed_complement_region_edge_iff vertices partition.val regions graph
      ((equivariantPartitionBlockPermutation quotientPartition).forward block)
      (step.forward (labels.forward first)) (step.forward (labels.forward second))
    exact (source_pool_assembly_local_iff partition.val regions graph c first second).symm.trans
      (before.symm.trans (preserved.trans (after.trans
        (source_pool_assembly_local_iff partition.val regions graph
          ((pointedPartitionRootPermutation partition.val permutation fixed partition.property).forward c)
          ((pointedPartitionFiberStep partition.val permutation fixed partition.property c).forward first)
          ((pointedPartitionFiberStep partition.val permutation fixed partition.property c).forward second)))))
  · intro invariant
    exact equivariant_pointed_complement_region_family_preserved vertices permutation fixed partition ⟨regions, invariant⟩

abbrev EquivariantCanonicalPointedComplementRegions {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :=
  {regions : CanonicalPointedComplementRegions partition.val //
    ∀ block, equivariantPartitionRegionStep (subtypeListing vertices (fun v => v ≠ h))
      (equivariantPointedComplementPartition permutation fixed partition) block (regions.val block) =
        regions.val ((equivariantPartitionBlockPermutation
          (equivariantPointedComplementPartition permutation fixed partition)).forward block)}

noncomputable def equivariantPointedComplementCanonicalRegionLabels {h : V}
    (vertices : FiniteListing V) (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (EquivariantPointedPartitionRegions permutation fixed partition)
      (EquivariantCanonicalPointedComplementRegions vertices permutation fixed partition) :=
  markedSubtypeLabels (pointedComplementRegionLabels vertices partition.val) _ _
    (pointed_complement_regions_invariant_iff vertices permutation fixed partition)

abbrev CanonicalEquivariantQuotientRegions {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :=
  {regions : EquivariantPartitionRegionFamily (subtypeListing vertices (fun v => v ≠ h))
      (equivariantPointedComplementPartition permutation fixed partition) //
    ∀ block, (regions.val block).fst = pointedQuotientBlockHeader partition.val block}

def equivariantCanonicalRegionFlattenLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (EquivariantCanonicalPointedComplementRegions vertices permutation fixed partition)
      (CanonicalEquivariantQuotientRegions vertices permutation fixed partition) where
  forward regions := ⟨⟨regions.val.val, regions.property⟩, regions.val.property⟩
  backward regions := ⟨⟨regions.val.val, regions.property⟩, regions.val.property⟩
  left_inverse _regions := Subtype.ext rfl
  right_inverse _regions := Subtype.ext rfl

noncomputable def equivariantPointedComplementRegionLabels {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h)
    (partition : EquivariantPointedPartition permutation h) :
    LabelIso (EquivariantPointedPartitionRegions permutation fixed partition)
      (CanonicalEquivariantQuotientRegions vertices permutation fixed partition) :=
  (equivariantPointedComplementCanonicalRegionLabels vertices permutation fixed partition).trans
    (equivariantCanonicalRegionFlattenLabels vertices permutation fixed partition)

end ReducibleFlow.Formal


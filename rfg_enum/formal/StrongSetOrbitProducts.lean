module
public import StrongSetAtomTransport
public import EquivariantSectionTransport
public import FinitePermutationCycleAtlas
public import StrongSetSignedCounts

@[expose] public section

/-! Whole actual strong atom sections split independently over EVERY
block permutation orbit, using its canonical finite cycle coordinates. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev StrongSetBlockOrbit {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  PermutationOrbit (equivariantPartitionBlockPermutation partition)

noncomputable def strongSetBlockCycleLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  (finitePermutationCycleLabels (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)).symm

noncomputable abbrev StrongSetBlockCyclePeriod (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :=
  finiteOrbitPeriod (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)

abbrev StrongSetCycleFiber (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (point : CyclicAtlasVertex (StrongSetBlockCyclePeriod vertices partition)) :=
  StrongSetAtom (PartitionBlock partition.val ((strongSetBlockCycleLabels vertices partition).forward point)) loops

noncomputable def strongSetCycleStep (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :=
  reindexedSectionStep (strongSetBlockCycleLabels vertices partition)
    (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)))
    (equivariantPartitionBlockPermutation partition)
    (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition))
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops) (strongSetAtomStep partition loops)

abbrev StrongSetCycleSections (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :=
  EquivariantSection
    (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)))
    (StrongSetCycleFiber vertices partition loops) (strongSetCycleStep vertices partition loops)

abbrev StrongSetOrbitFamily (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) :=
  EquivariantSection
    (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit))
    (fun k => StrongSetCycleFiber vertices partition loops ⟨orbit, k⟩)
    (fun k => strongSetCycleStep vertices partition loops ⟨orbit, k⟩)

noncomputable def strongSetCycleReindexLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    LabelIso (StrongSetAtomSection partition loops) (StrongSetCycleSections vertices partition loops) :=
  equivariantSectionReindexLabels (strongSetBlockCycleLabels vertices partition)
    (cyclicAtlasPermutation (StrongSetBlockCyclePeriod vertices partition)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition)))
    (equivariantPartitionBlockPermutation partition)
    (finite_orbit_coordinates_vertex_commutes (quotientListing vertices partition.val)
      (equivariantPartitionBlockPermutation partition))
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops) (strongSetAtomStep partition loops)

def strongSetCycleOrbitLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    LabelIso (StrongSetCycleSections vertices partition loops)
      (∀ orbit : StrongSetBlockOrbit partition, StrongSetOrbitFamily vertices partition loops orbit) where
  forward data orbit := ⟨fun k => data.val ⟨orbit, k⟩, fun k => data.property ⟨orbit, k⟩⟩
  backward families := ⟨fun point => (families point.fst).val point.snd,
    fun point => (families point.fst).property point.snd⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := funext (fun _ => Subtype.ext rfl)

noncomputable def strongSetOrbitProductLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    LabelIso (StrongSetAtomSection partition loops)
      (∀ orbit : StrongSetBlockOrbit partition, StrongSetOrbitFamily vertices partition loops orbit) :=
  (strongSetCycleReindexLabels vertices partition loops).trans (strongSetCycleOrbitLabels vertices partition loops)

noncomputable def strongSetOrbitFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) : FiniteListing (StrongSetOrbitFamily vertices partition loops orbit) :=
  equivariantSectionListing (finListing (StrongSetBlockCyclePeriod vertices partition orbit))
    (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit))
    (fun k => StrongSetCycleFiber vertices partition loops ⟨orbit, k⟩)
    (fun k => strongSetAtomListing
      (partitionBlockListing vertices partition.val ((strongSetBlockCycleLabels vertices partition).forward ⟨orbit, k⟩)) loops)
    (fun k => strongSetCycleStep vertices partition loops ⟨orbit, k⟩)

theorem strong_set_whole_orbit_product (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    finiteCardinality ⟨strongSetAtomSectionListing vertices partition loops⟩ =
      ((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
        finiteCardinality ⟨strongSetOrbitFamilyListing vertices partition loops orbit⟩)).prod := by
  let indices := equivariantPartitionBlockOrbitListing vertices partition
  let fibers := strongSetOrbitFamilyListing vertices partition loops
  let labels := strongSetOrbitProductLabels vertices partition loops
  exact (cardinality_bijection _ ⟨generalPiListing indices fibers⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans
      (cardinality_pi_general indices (fun orbit => ⟨fibers orbit⟩) ⟨generalPiListing indices fibers⟩)

theorem strong_set_whole_signed_orbit_product (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) :
    sccSourceDiscreteSignedCount vertices permutation loops =
      ((equivariantSetPartitionListing vertices permutation).elements.map (fun partition =>
        AlternatingSign (strongSetBlockOrbitCount vertices partition) *
          (((equivariantPartitionBlockOrbitListing vertices partition).elements.map (fun orbit =>
            finiteCardinality ⟨strongSetOrbitFamilyListing vertices partition loops orbit⟩)).prod : Int))).sum := by
  have rows := congrArg List.sum (List.map_congr_left
    (l := (equivariantSetPartitionListing vertices permutation).elements) (fun partition _ =>
      congrArg (fun n : Nat => AlternatingSign (strongSetBlockOrbitCount vertices partition) * (n : Int))
        (strong_set_whole_orbit_product vertices partition loops)))
  exact (strong_set_whole_signed_section_count vertices permutation loops).trans rows

end ReducibleFlow.Formal


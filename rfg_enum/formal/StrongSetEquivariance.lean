module
public import StrongSetBijection
public import EquivariantPartitionRegionFamilies

@[expose] public section

/-! Full block covariance is equivalent to the actual graph invariance.
The block step maps physical vertices by the supplied permutation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev StrongSetCovariantAtoms {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (loops : Bool) :=
  {atoms : StrongSetAtoms partition.val loops // ∀ C (x y : PartitionBlock partition.val C),
    (atoms C).val x y ↔
      (atoms ((equivariantPartitionBlockPermutation partition).forward C)).val
        ((equivariantPartitionFiberStep partition C).forward x)
        ((equivariantPartitionFiberStep partition C).forward y)}

abbrev StrongSetEquivariantData (permutation : LabelIso V V) (loops : Bool) :=
  Sigma (fun partition : EquivariantSetPartition permutation => StrongSetCovariantAtoms partition loops)

def strongSetEquivariantUnderlying {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetEquivariantData permutation loops) : StrongSetAssembly V loops :=
  ⟨data.fst.val, data.snd.val⟩

theorem strong_set_covariance_invariant {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetEquivariantData permutation loops) :
    PermutationInvariant permutation (strongSetEquivariantUnderlying data).relation := by
  intro a b
  constructor
  · rintro ⟨C, x, y, first, second, edge⟩
    exact ⟨(equivariantPartitionBlockPermutation data.fst).forward C,
      (equivariantPartitionFiberStep data.fst C).forward x,
      (equivariantPartitionFiberStep data.fst C).forward y,
      congrArg permutation.forward first, congrArg permutation.forward second,
      (data.snd.property C x y).mp edge⟩
  · intro edge
    have same : data.fst.val.r a b := (data.fst.property a b).mpr
      (strong_set_edge_same (strongSetEquivariantUnderlying data) edge)
    let C := Quotient.mk data.fst.val a
    let x : PartitionBlock data.fst.val C := ⟨a, rfl⟩
    let y : PartitionBlock data.fst.val C := ⟨b, (Quotient.sound same).symm⟩
    have localForward := (strong_set_local_iff (strongSetEquivariantUnderlying data)
      ((equivariantPartitionBlockPermutation data.fst).forward C)
      ((equivariantPartitionFiberStep data.fst C).forward x)
      ((equivariantPartitionFiberStep data.fst C).forward y)).mp edge
    exact (strong_set_local_iff (strongSetEquivariantUnderlying data) C x y).mpr
      ((data.snd.property C x y).mpr localForward)

abbrev StrongSetFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  {graph : StrongSetGraph V loops // PermutationInvariant permutation graph.val}

def strongSetFixedExtract {permutation : LabelIso V V} {loops : Bool}
    (graph : StrongSetFixedGraph permutation loops) : StrongSetEquivariantData permutation loops :=
  ⟨sccSourceEquivariantPartition permutation graph.val.val graph.property,
    ⟨(strongSetExtract graph.val).atoms, fun _ x y => graph.property x.val y.val⟩⟩

def strongSetFixedReconstruct {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetEquivariantData permutation loops) : StrongSetFixedGraph permutation loops :=
  ⟨strongSetReconstruct (strongSetEquivariantUnderlying data), strong_set_covariance_invariant data⟩

theorem strong_set_equivariant_underlying_extract {permutation : LabelIso V V} {loops : Bool}
    (graph : StrongSetFixedGraph permutation loops) :
    strongSetEquivariantUnderlying (strongSetFixedExtract graph) = strongSetExtract graph.val := rfl

theorem strong_set_equivariant_underlying_injective {permutation : LabelIso V V} {loops : Bool}
    (first second : StrongSetEquivariantData permutation loops)
    (same : strongSetEquivariantUnderlying first = strongSetEquivariantUnderlying second) : first = second := by
  obtain ⟨⟨firstPartition, firstInvariant⟩, ⟨firstAtoms, firstCovariance⟩⟩ := first
  obtain ⟨⟨secondPartition, secondInvariant⟩, ⟨secondAtoms, secondCovariance⟩⟩ := second
  have partitions : firstPartition = secondPartition := congrArg StrongSetAssembly.partition same
  subst secondPartition
  have atoms : firstAtoms = secondAtoms := by
    cases same
    rfl
  subst secondAtoms
  rfl

theorem strong_set_fixed_graph_roundtrip {permutation : LabelIso V V} {loops : Bool}
    (graph : StrongSetFixedGraph permutation loops) :
    strongSetFixedReconstruct (strongSetFixedExtract graph) = graph :=
  Subtype.ext (strong_set_graph_roundtrip graph.val)

theorem strong_set_covariant_atoms_roundtrip {permutation : LabelIso V V} {loops : Bool}
    (data : StrongSetEquivariantData permutation loops) :
    strongSetFixedExtract (strongSetFixedReconstruct data) = data :=
  strong_set_equivariant_underlying_injective _ data
    (strong_set_atoms_roundtrip (strongSetEquivariantUnderlying data))

def strongSetFixedLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso (StrongSetFixedGraph permutation loops) (StrongSetEquivariantData permutation loops) where
  forward := strongSetFixedExtract
  backward := strongSetFixedReconstruct
  left_inverse := strong_set_fixed_graph_roundtrip
  right_inverse := strong_set_covariant_atoms_roundtrip

noncomputable def strongSetCovariantAtomsListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (loops : Bool) (partition : EquivariantSetPartition permutation) :
    FiniteListing (StrongSetCovariantAtoms partition loops) :=
  subtypeListing (strongSetAtomsListing vertices loops partition.val) _

noncomputable def strongSetEquivariantDataListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) : FiniteListing (StrongSetEquivariantData permutation loops) :=
  sigmaListing (equivariantSetPartitionListing vertices permutation) (strongSetCovariantAtomsListing vertices loops)

end ReducibleFlow.Formal


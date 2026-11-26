module
public import StrongSetEquivariance

@[expose] public section

/-! Exact transport-section interface for nonempty strong SET atoms.
All section data is actual block graph data, with both inverse maps. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def strongSetTransportAtom (labels : LabelIso V W) {loops : Bool} (atom : StrongSetAtom V loops) :
    StrongSetAtom W loops :=
  ⟨transportedRelation labels atom.val,
    graph_iso_strong (transportedRelationIso labels atom.val) atom.property.1, by
      cases loops with
      | true => trivial
      | false => exact fun v => atom.property.2 (labels.backward v)⟩

def strongSetAtomStep {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (loops : Bool) (C : Quotient partition.val) :
    StrongSetAtom (PartitionBlock partition.val C) loops →
      StrongSetAtom (PartitionBlock partition.val ((equivariantPartitionBlockPermutation partition).forward C)) loops :=
  strongSetTransportAtom (equivariantPartitionFiberStep partition C)

abbrev StrongSetAtomSection {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (loops : Bool) :=
  EquivariantSection (equivariantPartitionBlockPermutation partition)
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops) (strongSetAtomStep partition loops)

theorem strong_set_covariance_section_iff {permutation : LabelIso V V}
    (partition : EquivariantSetPartition permutation) (loops : Bool) (atoms : StrongSetAtoms partition.val loops) :
    (∀ C (x y : PartitionBlock partition.val C),
      (atoms C).val x y ↔
        (atoms ((equivariantPartitionBlockPermutation partition).forward C)).val
          ((equivariantPartitionFiberStep partition C).forward x)
          ((equivariantPartitionFiberStep partition C).forward y)) ↔
      (∀ C, strongSetAtomStep partition loops C (atoms C) =
        atoms ((equivariantPartitionBlockPermutation partition).forward C)) := by
  constructor
  · intro covariance C
    apply Subtype.ext
    funext a b
    apply propext
    have same := covariance C ((equivariantPartitionFiberStep partition C).backward a)
      ((equivariantPartitionFiberStep partition C).backward b)
    rw [(equivariantPartitionFiberStep partition C).right_inverse,
      (equivariantPartitionFiberStep partition C).right_inverse] at same
    exact same
  · intro coherence C x y
    have same := congrArg (fun atom => atom.val
      ((equivariantPartitionFiberStep partition C).forward x)
      ((equivariantPartitionFiberStep partition C).forward y)) (coherence C)
    change (atoms C).val
      ((equivariantPartitionFiberStep partition C).backward ((equivariantPartitionFiberStep partition C).forward x))
      ((equivariantPartitionFiberStep partition C).backward ((equivariantPartitionFiberStep partition C).forward y)) = _ at same
    rw [(equivariantPartitionFiberStep partition C).left_inverse,
      (equivariantPartitionFiberStep partition C).left_inverse] at same
    exact Iff.of_eq same

def strongSetSectionLabels {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation)
    (loops : Bool) : LabelIso (StrongSetCovariantAtoms partition loops) (StrongSetAtomSection partition loops) where
  forward atoms := ⟨atoms.val, (strong_set_covariance_section_iff partition loops atoms.val).mp atoms.property⟩
  backward coherent := ⟨coherent.val, (strong_set_covariance_section_iff partition loops coherent.val).mpr coherent.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

noncomputable def strongSetAtomSectionListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    FiniteListing (StrongSetAtomSection partition loops) :=
  equivariantSectionListing (quotientListing vertices partition.val)
    (equivariantPartitionBlockPermutation partition)
    (fun C => StrongSetAtom (PartitionBlock partition.val C) loops)
    (fun C => strongSetAtomListing (partitionBlockListing vertices partition.val C) loops)
    (strongSetAtomStep partition loops)

theorem strong_set_actual_section_cardinality (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool) :
    finiteCardinality ⟨strongSetCovariantAtomsListing vertices loops partition⟩ =
      finiteCardinality ⟨strongSetAtomSectionListing vertices partition loops⟩ :=
  cardinality_bijection _ _ (strongSetSectionLabels partition loops).forward
    (strongSetSectionLabels partition loops).backward (strongSetSectionLabels partition loops).left_inverse
    (strongSetSectionLabels partition loops).right_inverse

end ReducibleFlow.Formal


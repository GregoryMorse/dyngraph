module
public import EquivariantSourcePoolReturnCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem invariant_relation_sink_permutation_iff (permutation : LabelIso V V) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (vertex : V) :
    Sink E vertex ↔ Sink E (permutation.forward vertex) := by
  constructor
  · intro sink next edge
    have original : E vertex (permutation.backward next) :=
      (invariant vertex (permutation.backward next)).mpr
        (by rw [permutation.right_inverse]; exact edge)
    exact sink _ original
  · intro sink next edge
    exact sink _ ((invariant vertex next).mp edge)

def equivariantPointedPartitionSinkPredicate {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition) :
    InvariantPredicate (pointedPartitionRootPermutation partition.val permutation fixed partition.property) :=
  ⟨Sink (headerCondensation (regionAssemblyHeaderOwner partition.val) graph.val.val.fst.val),
    invariant_relation_sink_permutation_iff _
      (header_condensation_permutation_invariant (regionAssemblyHeaderOwner partition.val)
        (fixedRootComplementPermutation permutation h fixed)
        (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
        (fun tail => (pointed_partition_header_owner_commutes partition.val permutation fixed partition.property tail).symm)
        graph.val.property.1)⟩

def PartitionReturnHit {h : V} (partition : PointedPartition V h) (bits : RootComplement h → Prop)
    (c : PartitionRoot partition) : Prop :=
  ∃ vertex : RootComplement h, partition.owner vertex.val = c.val ∧ bits vertex

theorem equivariant_partition_return_hit_permutation_iff {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (bits : InvariantPredicate (fixedRootComplementPermutation permutation h fixed)) (c : PartitionRoot partition.val) :
    PartitionReturnHit partition.val bits.val c ↔
      PartitionReturnHit partition.val bits.val
        ((pointedPartitionRootPermutation partition.val permutation fixed partition.property).forward c) := by
  constructor
  · intro ⟨vertex, member, selected⟩
    exact ⟨(fixedRootComplementPermutation permutation h fixed).forward vertex,
      (partition.property vertex.val).trans (congrArg permutation.forward member),
      (bits.property vertex).mp selected⟩
  · intro ⟨vertex, member, selected⟩
    let original := (fixedRootComplementPermutation permutation h fixed).backward vertex
    have oldMember : partition.val.owner original.val = c.val :=
      (pointed_partition_owner_backward_commutes partition.val permutation partition.property vertex.val).trans
        ((congrArg permutation.backward member).trans (permutation.left_inverse c.val))
    have oldSelected : bits.val original := by
      apply (bits.property original).mpr
      rw [(fixedRootComplementPermutation permutation h fixed).right_inverse]
      exact selected
    exact ⟨original, oldMember, oldSelected⟩

def equivariantPointedPartitionReturnHitPredicate {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (bits : InvariantPredicate (fixedRootComplementPermutation permutation h fixed)) :
    InvariantPredicate (pointedPartitionRootPermutation partition.val permutation fixed partition.property) :=
  ⟨PartitionReturnHit partition.val bits.val,
    equivariant_partition_return_hit_permutation_iff permutation fixed partition bits⟩

theorem invariant_predicate_implication_orbit_iff (permutation : LabelIso V V)
    (first second : InvariantPredicate permutation) :
    (∀ vertex, first.val vertex → second.val vertex) ↔
      ∀ orbit : PermutationOrbit permutation,
        (invariantPredicateOrbitLabels permutation).forward first orbit →
          (invariantPredicateOrbitLabels permutation).forward second orbit := by
  constructor
  · intro implication orbit
    induction orbit using Quotient.inductionOn with
    | h vertex => exact implication vertex
  · intro implication vertex
    exact implication (permutationOrbitOf permutation vertex)

theorem equivariant_partition_return_coverage_orbit_iff {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h)
    (graph : EquivariantPointedPartitionPoolGraph permutation fixed partition)
    (bits : InvariantPredicate (fixedRootComplementPermutation permutation h fixed)) :
    CoversPartitionSinks partition.val graph.val.val bits.val ↔
      ∀ orbit : PermutationOrbit (pointedPartitionRootPermutation partition.val permutation fixed partition.property),
        (invariantPredicateOrbitLabels _).forward
          (equivariantPointedPartitionSinkPredicate permutation fixed partition graph) orbit →
        (invariantPredicateOrbitLabels _).forward
          (equivariantPointedPartitionReturnHitPredicate permutation fixed partition bits) orbit :=
  invariant_predicate_implication_orbit_iff _
    (equivariantPointedPartitionSinkPredicate permutation fixed partition graph)
    (equivariantPointedPartitionReturnHitPredicate permutation fixed partition bits)

end ReducibleFlow.Formal


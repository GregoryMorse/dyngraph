module
public import EquivariantPoolHeaderRelabeling
public import EquivariantPointedQuotientPartitions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z} {P : Type p}

def equivariantPoolHeaderTransportLabels (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    LabelIso (EquivariantPoolHeaderGraph first firstTail firstHead poolPermutation)
      (EquivariantPoolHeaderGraph second secondTail secondHead poolPermutation) where
  forward := transportEquivariantPoolHeaderGraph tails heads first second owners
    firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes
  backward := transportEquivariantPoolHeaderGraph tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm)
    secondTail firstTail secondHead firstHead poolPermutation
    (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
    (conjugate_backward_commutes heads firstHead secondHead headCommutes)
  left_inverse := transport_equivariant_pool_header_roundtrip tails heads first second owners
    firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes
  right_inverse graph := Subtype.ext (transport_pool_header_graph_roundtrip tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm) graph.val)

def equivariantReachableHeaderTransportLabels (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    LabelIso (EquivariantReachablePoolHeaderGraph first firstTail firstHead poolPermutation)
      (EquivariantReachablePoolHeaderGraph second secondTail secondHead poolPermutation) :=
  markedSubtypeLabels
    (equivariantPoolHeaderTransportLabels tails heads first second owners
      firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes) _ _ (fun graph => by
        constructor
        · intro reached head
          exact (transport_pool_header_reached_iff tails heads first second owners graph.val head).mp
            (reached (heads.forward head))
        · intro reached head
          have next := (transport_pool_header_reached_iff tails heads first second owners graph.val (heads.backward head)).mpr
            (reached (heads.backward head))
          rw [heads.right_inverse] at next
          exact next)

def equivariantPointedQuotientPoolGraphLabels {h : V} (permutation : LabelIso V V)
    (fixed : permutation.forward h = h) (partition : EquivariantPointedPartition permutation h) :
    LabelIso (EquivariantPointedPartitionPoolGraph permutation fixed partition)
      (EquivariantReachablePoolHeaderGraph (Quotient.mk (pointedComplementSetoid partition.val))
        (fixedRootComplementPermutation permutation h fixed)
        (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
        sourceRootPoolPermutation) :=
  equivariantReachableHeaderTransportLabels (LabelIso.identity (RootComplement h))
    (pointedPartitionQuotientHeaderLabels partition.val)
    (regionAssemblyHeaderOwner partition.val) (Quotient.mk (pointedComplementSetoid partition.val))
    (pointed_quotient_header_owner partition.val)
    (fixedRootComplementPermutation permutation h fixed) (fixedRootComplementPermutation permutation h fixed)
    (pointedPartitionRootPermutation partition.val permutation fixed partition.property)
    (equivariantPartitionBlockPermutation (equivariantPointedComplementPartition permutation fixed partition))
    sourceRootPoolPermutation (fun _ => rfl) (equivariant_pointed_quotient_header_commutes permutation fixed partition)

end ReducibleFlow.Formal


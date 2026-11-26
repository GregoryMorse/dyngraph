module
public import EquivariantMarkedHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z}

def transportEquivariantAcyclicHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantAcyclicHeaderGraph first firstTail firstHead) :
    EquivariantAcyclicHeaderGraph second secondTail secondHead :=
  ⟨transportAcyclicHeaderGraph tails heads first second owners graph.val,
    relabeled_header_edges_invariant tails heads firstTail secondTail firstHead secondHead
      tailCommutes headCommutes graph.property⟩

theorem transport_equivariant_acyclic_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantAcyclicHeaderGraph first firstTail firstHead) :
    transportEquivariantAcyclicHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantAcyclicHeaderGraph tails heads first second owners
        firstTail secondTail firstHead secondHead tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_acyclic_header_graph_roundtrip tails heads first second owners graph.val)

theorem equivariant_acyclic_header_count_relabel
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing sourceTails sourceHeads first firstTail firstHead⟩ =
      finiteCardinality ⟨equivariantAcyclicHeaderGraphListing targetTails targetHeads second secondTail secondHead⟩ := by
  let forward := transportEquivariantAcyclicHeaderGraph tails heads first second owners
    firstTail secondTail firstHead secondHead tailCommutes headCommutes
  let backward := transportEquivariantAcyclicHeaderGraph tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm)
    secondTail firstTail secondHead firstHead
    (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
    (conjugate_backward_commutes heads firstHead secondHead headCommutes)
  apply cardinality_bijection _ _ forward backward
  · exact transport_equivariant_acyclic_header_roundtrip tails heads first second owners
      firstTail secondTail firstHead secondHead tailCommutes headCommutes
  · intro graph
    apply Subtype.ext
    exact transport_acyclic_header_graph_roundtrip tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) graph.val

end ReducibleFlow.Formal


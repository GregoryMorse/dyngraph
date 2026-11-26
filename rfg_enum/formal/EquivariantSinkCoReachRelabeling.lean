module
public import EquivariantSinkCoReachSupport
public import EquivariantPoolHeaderRelabeling
public import SinkCoReachRelabeling
public import InvariantPredicateRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {V : Type u} {W : Type v} {I : Type w} {J : Type z} {P : Type p}

def transportEquivariantReachableSinkPoolGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (graph : EquivariantReachableSinkPoolHeaderGraph first firstTail firstHead pool) :
    EquivariantReachableSinkPoolHeaderGraph second secondTail secondHead pool :=
  (⟨transportEquivariantPoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead
      pool tailCommutes headCommutes graph.fst.val,
    (transportReachablePoolHeaderGraph tails heads first second owners
      ⟨graph.fst.val.val, graph.fst.property⟩).property⟩,
    relabelInvariantPredicate tails firstTail secondTail tailCommutes graph.snd)

theorem transport_equivariant_sink_pool_coreached_iff (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (graph : EquivariantReachableSinkPoolHeaderGraph first firstTail firstHead pool) (head : I) :
    SinkPoolCoReached (equivariantSinkPoolBase (transportEquivariantReachableSinkPoolGraph tails heads first second
      owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph)) (heads.forward head) ↔
      SinkPoolCoReached (equivariantSinkPoolBase graph) head :=
  transport_sink_pool_co_reached_iff tails heads first second owners (equivariantSinkPoolBase graph) head

theorem transport_equivariant_reachable_sink_pool_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (graph : EquivariantReachableSinkPoolHeaderGraph first firstTail firstHead pool) :
    transportEquivariantReachableSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantReachableSinkPoolGraph tails heads first second owners
        firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph) = graph := by
  apply Prod.ext
  · apply Subtype.ext
    exact transport_equivariant_pool_header_roundtrip tails heads first second owners firstTail secondTail
      firstHead secondHead pool tailCommutes headCommutes graph.fst.val
  · exact (invariantPredicateRelabelLabels tails firstTail secondTail tailCommutes).left_inverse graph.snd

def transportEquivariantCoReachSinkPoolGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (graph : EquivariantCoReachSinkPoolHeaderGraph first firstTail firstHead pool) :
    EquivariantCoReachSinkPoolHeaderGraph second secondTail secondHead pool :=
  ⟨transportEquivariantReachableSinkPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead
    pool tailCommutes headCommutes graph.val, fun head => by
      have reached := (transport_equivariant_sink_pool_coreached_iff tails heads first second owners firstTail secondTail
        firstHead secondHead pool tailCommutes headCommutes graph.val (heads.backward head)).mpr
        (graph.property (heads.backward head))
      rw [heads.right_inverse] at reached
      exact reached⟩

theorem transport_equivariant_coreach_sink_pool_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (graph : EquivariantCoReachSinkPoolHeaderGraph first firstTail firstHead pool) :
    transportEquivariantCoReachSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantCoReachSinkPoolGraph tails heads first second owners firstTail secondTail
        firstHead secondHead pool tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_equivariant_reachable_sink_pool_roundtrip tails heads first second owners firstTail secondTail
    firstHead secondHead pool tailCommutes headCommutes graph.val)

def transportEquivariantExactCoReachSinkPoolGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (leftMarks : InvariantPredicate firstHead) (rightMarks : InvariantPredicate secondHead)
    (marks : ∀ head, rightMarks.val (heads.forward head) ↔ leftMarks.val head)
    (graph : EquivariantExactCoReachSinkPoolHeaderGraph first firstTail firstHead pool leftMarks) :
    EquivariantExactCoReachSinkPoolHeaderGraph second secondTail secondHead pool rightMarks :=
  ⟨transportEquivariantReachableSinkPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead
    pool tailCommutes headCommutes graph.val, fun head => by
      have reached := (transport_equivariant_sink_pool_coreached_iff tails heads first second owners firstTail secondTail
        firstHead secondHead pool tailCommutes headCommutes graph.val (heads.backward head)).trans
        ((graph.property (heads.backward head)).trans (marks (heads.backward head)).symm)
      rw [heads.right_inverse] at reached
      exact reached⟩

theorem transport_equivariant_exact_coreach_sink_pool_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (leftMarks : InvariantPredicate firstHead) (rightMarks : InvariantPredicate secondHead)
    (marks : ∀ head, rightMarks.val (heads.forward head) ↔ leftMarks.val head)
    (graph : EquivariantExactCoReachSinkPoolHeaderGraph first firstTail firstHead pool leftMarks) :
    transportEquivariantExactCoReachSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      rightMarks leftMarks (header_marks_backward heads leftMarks.val rightMarks.val marks)
      (transportEquivariantExactCoReachSinkPoolGraph tails heads first second owners firstTail secondTail
        firstHead secondHead pool tailCommutes headCommutes leftMarks rightMarks marks graph) = graph :=
  Subtype.ext (transport_equivariant_reachable_sink_pool_roundtrip tails heads first second owners firstTail secondTail
    firstHead secondHead pool tailCommutes headCommutes graph.val)

theorem equivariant_coreach_sink_pool_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head)) :
    finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools sourceTails sourceHeads first firstTail firstHead pool⟩ =
      finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing pools targetTails targetHeads second secondTail secondHead pool⟩ :=
  cardinality_bijection _ _
    (transportEquivariantCoReachSinkPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes)
    (transportEquivariantCoReachSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes) (conjugate_backward_commutes heads firstHead secondHead headCommutes))
    (transport_equivariant_coreach_sink_pool_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes)
    (transport_equivariant_coreach_sink_pool_roundtrip tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes) (conjugate_backward_commutes heads firstHead secondHead headCommutes))

theorem equivariant_exact_coreach_sink_pool_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (pool : LabelIso P P)
    (tailCommutes : ∀ tail, tails.forward (firstTail.forward tail) = secondTail.forward (tails.forward tail))
    (headCommutes : ∀ head, heads.forward (firstHead.forward head) = secondHead.forward (heads.forward head))
    (leftMarks : InvariantPredicate firstHead) (rightMarks : InvariantPredicate secondHead)
    (marks : ∀ head, rightMarks.val (heads.forward head) ↔ leftMarks.val head) :
    finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools sourceTails sourceHeads first firstTail firstHead pool leftMarks⟩ =
      finiteCardinality ⟨equivariantExactCoReachSinkPoolHeaderGraphListing pools targetTails targetHeads second secondTail secondHead pool rightMarks⟩ :=
  cardinality_bijection _ _
    (transportEquivariantExactCoReachSinkPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead pool
      tailCommutes headCommutes leftMarks rightMarks marks)
    (transportEquivariantExactCoReachSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes) (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      rightMarks leftMarks (header_marks_backward heads leftMarks.val rightMarks.val marks))
    (transport_equivariant_exact_coreach_sink_pool_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool
      tailCommutes headCommutes leftMarks rightMarks marks)
    (transport_equivariant_exact_coreach_sink_pool_roundtrip tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes) (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      rightMarks leftMarks (header_marks_backward heads leftMarks.val rightMarks.val marks))

end ReducibleFlow.Formal


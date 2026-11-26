module
public import EquivariantReachableSetDecomposition
public import PoolHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z} {P : Type p}

theorem relabeled_pool_feeds_invariant (heads : LabelIso I J) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P) (commutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (feeds : P → I → Prop) (invariant : ∀ pool i, feeds pool i ↔ feeds (poolPermutation.forward pool) (firstHead.forward i)) :
    ∀ pool j, relabeledPoolFeeds heads feeds pool j ↔
      relabeledPoolFeeds heads feeds (poolPermutation.forward pool) (secondHead.forward j) := by
  intro pool j
  change feeds pool (heads.backward j) ↔ feeds (poolPermutation.forward pool) (heads.backward (secondHead.forward j))
  rw [conjugate_backward_commutes heads firstHead secondHead commutes j]
  exact invariant pool _

def transportEquivariantPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantPoolHeaderGraph first firstTail firstHead poolPermutation) :
    EquivariantPoolHeaderGraph second secondTail secondHead poolPermutation :=
  ⟨transportPoolHeaderGraph tails heads first second owners graph.val,
    relabeled_header_edges_invariant tails heads firstTail secondTail firstHead secondHead tailCommutes headCommutes graph.property.1,
    relabeled_pool_feeds_invariant heads firstHead secondHead poolPermutation headCommutes graph.val.snd graph.property.2⟩

theorem transport_equivariant_pool_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantPoolHeaderGraph first firstTail firstHead poolPermutation) :
    transportEquivariantPoolHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead poolPermutation
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantPoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead
        poolPermutation tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_pool_header_graph_roundtrip tails heads first second owners graph.val)

def transportEquivariantExactPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantExactPoolHeaderGraph first firstTail firstHead poolPermutation leftMarks) :
    EquivariantExactPoolHeaderGraph second secondTail secondHead poolPermutation rightMarks :=
  ⟨transportEquivariantPoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead
    poolPermutation tailCommutes headCommutes graph.val,
    (transportExactPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks ⟨graph.val.val, graph.property⟩).property⟩

theorem transport_equivariant_exact_pool_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantExactPoolHeaderGraph first firstTail firstHead poolPermutation leftMarks) :
    transportEquivariantExactPoolHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead poolPermutation
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantExactPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
        firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_equivariant_pool_header_roundtrip tails heads first second owners firstTail secondTail
    firstHead secondHead poolPermutation tailCommutes headCommutes graph.val)

theorem equivariant_exact_pool_header_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W) (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools sourceTails sourceHeads first firstTail firstHead poolPermutation leftMarks⟩ =
      finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools targetTails targetHeads second secondTail secondHead poolPermutation rightMarks⟩ := by
  let forward := transportEquivariantExactPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
    firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes
  let backward := transportEquivariantExactPoolHeaderGraph tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead poolPermutation
    (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
    (conjugate_backward_commutes heads firstHead secondHead headCommutes)
  apply cardinality_bijection _ _ forward backward
  · exact transport_equivariant_exact_pool_header_roundtrip tails heads first second owners leftMarks rightMarks marks
      firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes
  · intro graph
    apply Subtype.ext
    apply Subtype.ext
    have raw := transport_pool_header_graph_roundtrip tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) graph.val.val
    exact raw

theorem equivariant_reachable_pool_header_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W) (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools sourceTails sourceHeads first firstTail firstHead poolPermutation⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools targetTails targetHeads second secondTail secondHead poolPermutation⟩ :=
  (equivariant_full_reached_header_count pools sourceTails sourceHeads first firstTail firstHead poolPermutation).symm.trans
    ((equivariant_exact_pool_header_count_relabel pools sourceTails targetTails sourceHeads targetHeads tails heads first second owners
      (allInvariantPredicate firstHead).val (allInvariantPredicate secondHead).val (fun _ => Iff.rfl)
      firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes).trans
      (equivariant_full_reached_header_count pools targetTails targetHeads second secondTail secondHead poolPermutation))

end ReducibleFlow.Formal


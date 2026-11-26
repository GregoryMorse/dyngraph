module
public import EquivariantMarkedPoolFullProperCounting
public import EquivariantPoolHeaderRelabeling
public import HeaderSinkRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z} {P : Type p}

def transportEquivariantMarkedPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantMarkedPoolHeaderGraph first leftMarks firstTail firstHead poolPermutation) :
    EquivariantMarkedPoolHeaderGraph second rightMarks secondTail secondHead poolPermutation :=
  ⟨transportEquivariantPoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead
      poolPermutation tailCommutes headCommutes graph.val,
    (transportMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks
      ⟨graph.val.val.fst, graph.property⟩).property⟩

theorem transport_equivariant_marked_pool_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantMarkedPoolHeaderGraph first leftMarks firstTail firstHead poolPermutation) :
    transportEquivariantMarkedPoolHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead poolPermutation
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantMarkedPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
        firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_equivariant_pool_header_roundtrip tails heads first second owners firstTail secondTail
    firstHead secondHead poolPermutation tailCommutes headCommutes graph.val)

def transportEquivariantExactMarkedPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (leftRequired : I → Prop) (rightRequired : J → Prop)
    (required : ∀ i, rightRequired (heads.forward i) ↔ leftRequired i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantExactMarkedPoolHeaderGraph first leftMarks firstTail firstHead poolPermutation leftRequired) :
    EquivariantExactMarkedPoolHeaderGraph second rightMarks secondTail secondHead poolPermutation rightRequired :=
  ⟨transportEquivariantMarkedPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
      firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes graph.val,
    (transportExactPoolHeaderGraph tails heads first second owners leftRequired rightRequired required
      ⟨graph.val.val.val, graph.property⟩).property⟩

theorem transport_equivariant_exact_marked_pool_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J) (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (leftRequired : I → Prop) (rightRequired : J → Prop)
    (required : ∀ i, rightRequired (heads.forward i) ↔ leftRequired i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantExactMarkedPoolHeaderGraph first leftMarks firstTail firstHead poolPermutation leftRequired) :
    transportEquivariantExactMarkedPoolHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks) rightRequired leftRequired
      (header_marks_backward heads leftRequired rightRequired required) secondTail firstTail secondHead firstHead poolPermutation
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantExactMarkedPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
        leftRequired rightRequired required firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_equivariant_marked_pool_header_roundtrip tails heads first second owners leftMarks rightMarks marks
    firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes graph.val)

theorem equivariant_exact_marked_pool_header_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W) (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (leftRequired : I → Prop) (rightRequired : J → Prop)
    (required : ∀ i, rightRequired (heads.forward i) ↔ leftRequired i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks
      firstTail firstHead poolPermutation leftRequired⟩ =
      finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools targetTails targetHeads second rightMarks
        secondTail secondHead poolPermutation rightRequired⟩ := by
  let forward := transportEquivariantExactMarkedPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
    leftRequired rightRequired required firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes
  let backward := transportEquivariantExactMarkedPoolHeaderGraph tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) rightRequired leftRequired
    (header_marks_backward heads leftRequired rightRequired required) secondTail firstTail secondHead firstHead poolPermutation
    (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
    (conjugate_backward_commutes heads firstHead secondHead headCommutes)
  apply cardinality_bijection _ _ forward backward
  · exact transport_equivariant_exact_marked_pool_header_roundtrip tails heads first second owners leftMarks rightMarks marks
      leftRequired rightRequired required firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes
  · intro graph
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact transport_pool_header_graph_roundtrip tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) graph.val.val.val

theorem equivariant_reachable_marked_pool_header_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W) (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop) (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W) (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (poolPermutation : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks
      firstTail firstHead poolPermutation⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools targetTails targetHeads second rightMarks
        secondTail secondHead poolPermutation⟩ :=
  (equivariant_marked_pool_full_reached_count pools sourceTails sourceHeads first leftMarks firstTail firstHead poolPermutation).symm.trans
    ((equivariant_exact_marked_pool_header_count_relabel pools sourceTails targetTails sourceHeads targetHeads tails heads first second owners
      leftMarks rightMarks marks (allInvariantPredicate firstHead).val (allInvariantPredicate secondHead).val (fun _ => Iff.rfl)
      firstTail secondTail firstHead secondHead poolPermutation tailCommutes headCommutes).trans
      (equivariant_marked_pool_full_reached_count pools targetTails targetHeads second rightMarks secondTail secondHead poolPermutation))

end ReducibleFlow.Formal


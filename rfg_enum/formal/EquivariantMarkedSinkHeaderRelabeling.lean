module
public import EquivariantAcyclicHeaderRelabeling
public import HeaderSinkRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z}

abbrev EquivariantMarkedSinkHeaderGraph (owner : V → I) (required : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :=
  {graph : MarkedSinkHeaderGraph owner required // ∀ v i,
    graph.val.val v i ↔ graph.val.val (tailPermutation.forward v) (headPermutation.forward i)}

noncomputable def equivariantMarkedSinkHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (required : I → Prop) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :
    FiniteListing (EquivariantMarkedSinkHeaderGraph owner required tailPermutation headPermutation) :=
  subtypeListing (markedSinkHeaderGraphListing tails heads owner required) _

def transportEquivariantMarkedSinkHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantMarkedSinkHeaderGraph first leftMarks firstTail firstHead) :
    EquivariantMarkedSinkHeaderGraph second rightMarks secondTail secondHead :=
  ⟨transportMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks graph.val,
    relabeled_header_edges_invariant tails heads firstTail secondTail firstHead secondHead tailCommutes headCommutes graph.property⟩

theorem transport_equivariant_marked_sink_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantMarkedSinkHeaderGraph first leftMarks firstTail firstHead) :
    transportEquivariantMarkedSinkHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks
        firstTail secondTail firstHead secondHead tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_marked_sink_header_graph_roundtrip tails heads first second owners leftMarks rightMarks marks graph.val)

theorem equivariant_marked_sink_header_count_relabel
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J) (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i)) :
    finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing sourceTails sourceHeads first leftMarks firstTail firstHead⟩ =
      finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing targetTails targetHeads second rightMarks secondTail secondHead⟩ := by
  let forward := transportEquivariantMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks
    firstTail secondTail firstHead secondHead tailCommutes headCommutes
  let backward := transportEquivariantMarkedSinkHeaderGraph tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead
    (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
    (conjugate_backward_commutes heads firstHead secondHead headCommutes)
  apply cardinality_bijection _ _ forward backward
  · exact transport_equivariant_marked_sink_header_roundtrip tails heads first second owners leftMarks rightMarks marks
      firstTail secondTail firstHead secondHead tailCommutes headCommutes
  · intro graph
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext v i
    change graph.val.val.val (tails.forward (tails.backward v)) (heads.forward (heads.backward i)) = graph.val.val.val v i
    rw [tails.right_inverse, heads.right_inverse]

end ReducibleFlow.Formal


module
public import EquivariantPointedCoReachLayers
public import PointedCoReachRelabeling
public import EquivariantPoolHeaderRelabeling
public import InvariantPredicateRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {V : Type u} {W : Type v} {I : Type w} {J : Type z} {P : Type p}

def transportEquivariantReachablePoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantReachablePoolHeaderGraph first firstTail firstHead pool) :
    EquivariantReachablePoolHeaderGraph second secondTail secondHead pool :=
  ⟨transportEquivariantPoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph.val,
    (transportReachablePoolHeaderGraph tails heads first second owners ⟨graph.val.val, graph.property⟩).property⟩

theorem transport_equivariant_reachable_pool_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantReachablePoolHeaderGraph first firstTail firstHead pool) :
    transportEquivariantReachablePoolHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantReachablePoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_equivariant_pool_header_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph.val)

def transportEquivariantCoReachPointedPoolGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (firstExit : I) (secondExit : J) (exits : heads.forward firstExit = secondExit)
    (graph : EquivariantCoReachPointedPoolHeaderGraph first firstTail firstHead pool firstExit) :
    EquivariantCoReachPointedPoolHeaderGraph second secondTail secondHead pool secondExit :=
  ⟨transportEquivariantReachablePoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph.val,
    (transportCoReachPointedPoolHeaderGraph tails heads first second owners firstExit secondExit exits
      ⟨⟨graph.val.val.val, graph.val.property⟩, graph.property⟩).property⟩

theorem transport_equivariant_coreach_pointed_pool_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (firstExit : I) (secondExit : J) (exits : heads.forward firstExit = secondExit)
    (graph : EquivariantCoReachPointedPoolHeaderGraph first firstTail firstHead pool firstExit) :
    transportEquivariantCoReachPointedPoolGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      secondExit firstExit (label_iso_backward_root heads exits)
      (transportEquivariantCoReachPointedPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes
        firstExit secondExit exits graph) = graph :=
  Subtype.ext (transport_equivariant_reachable_pool_header_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph.val)

theorem equivariant_coreach_pointed_pool_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (firstExit : I) (secondExit : J) (exits : heads.forward firstExit = secondExit)
    :
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools sourceTails sourceHeads
      first firstTail firstHead pool firstExit⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools targetTails targetHeads
        second secondTail secondHead pool secondExit⟩ :=
  cardinality_bijection _ _
    (transportEquivariantCoReachPointedPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes firstExit secondExit exits)
    (transportEquivariantCoReachPointedPoolGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      secondExit firstExit (label_iso_backward_root heads exits))
    (transport_equivariant_coreach_pointed_pool_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes firstExit secondExit exits)
    (transport_equivariant_coreach_pointed_pool_roundtrip tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      secondExit firstExit (label_iso_backward_root heads exits))

def transportEquivariantExactCoReachPointedPoolGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (firstExit : I) (secondExit : J) (exits : heads.forward firstExit = secondExit)
    (leftMarks : InvariantPredicate firstHead) (rightMarks : InvariantPredicate secondHead)
    (marks : ∀ i, rightMarks.val (heads.forward i) ↔ leftMarks.val i)
    (graph : EquivariantExactCoReachPointedPoolHeaderGraph first firstTail firstHead pool firstExit leftMarks) :
    EquivariantExactCoReachPointedPoolHeaderGraph second secondTail secondHead pool secondExit rightMarks :=
  ⟨transportEquivariantReachablePoolHeaderGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph.val,
    (transportExactCoReachPointedPoolHeaderGraph tails heads first second owners firstExit secondExit exits leftMarks.val rightMarks.val marks
      ⟨⟨graph.val.val.val, graph.val.property⟩, graph.property⟩).property⟩

theorem transport_equivariant_exact_coreach_pointed_pool_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (firstExit : I) (secondExit : J) (exits : heads.forward firstExit = secondExit)
    (leftMarks : InvariantPredicate firstHead) (rightMarks : InvariantPredicate secondHead)
    (marks : ∀ i, rightMarks.val (heads.forward i) ↔ leftMarks.val i)
    (graph : EquivariantExactCoReachPointedPoolHeaderGraph first firstTail firstHead pool firstExit leftMarks) :
    transportEquivariantExactCoReachPointedPoolGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      secondExit firstExit (label_iso_backward_root heads exits) rightMarks leftMarks (header_marks_backward heads leftMarks.val rightMarks.val marks)
      (transportEquivariantExactCoReachPointedPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes
        firstExit secondExit exits leftMarks rightMarks marks graph) = graph :=
  Subtype.ext (transport_equivariant_reachable_pool_header_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes graph.val)

theorem equivariant_exact_coreach_pointed_pool_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing I) (targetHeads : FiniteListing J)
    (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J) (pool : LabelIso P P)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (firstExit : I) (secondExit : J) (exits : heads.forward firstExit = secondExit)
    (leftMarks : InvariantPredicate firstHead) (rightMarks : InvariantPredicate secondHead)
    (marks : ∀ i, rightMarks.val (heads.forward i) ↔ leftMarks.val i)
    :
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools sourceTails sourceHeads
      first firstTail firstHead pool firstExit leftMarks⟩ =
      finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools targetTails targetHeads
        second secondTail secondHead pool secondExit rightMarks⟩ :=
  cardinality_bijection _ _
    (transportEquivariantExactCoReachPointedPoolGraph tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes firstExit secondExit exits leftMarks rightMarks marks)
    (transportEquivariantExactCoReachPointedPoolGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      secondExit firstExit (label_iso_backward_root heads exits) rightMarks leftMarks (header_marks_backward heads leftMarks.val rightMarks.val marks))
    (transport_equivariant_exact_coreach_pointed_pool_roundtrip tails heads first second owners firstTail secondTail firstHead secondHead pool tailCommutes headCommutes firstExit secondExit exits leftMarks rightMarks marks)
    (transport_equivariant_exact_coreach_pointed_pool_roundtrip tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm)
      secondTail firstTail secondHead firstHead pool
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      secondExit firstExit (label_iso_backward_root heads exits) rightMarks leftMarks (header_marks_backward heads leftMarks.val rightMarks.val marks))

end ReducibleFlow.Formal


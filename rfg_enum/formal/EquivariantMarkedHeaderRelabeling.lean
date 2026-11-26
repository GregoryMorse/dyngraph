module
public import InvariantSubsetPermutations
public import MarkedHeaderGraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u} {W : Type w} {I : Type v} {J : Type z}

theorem relabeled_header_edges_invariant (tails : LabelIso V W) (heads : LabelIso I J)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    {edges : V → I → Prop}
    (invariant : ∀ v i, edges v i ↔ edges (firstTail.forward v) (firstHead.forward i)) :
    ∀ w j, relabeledHeaderEdges tails heads edges w j ↔
      relabeledHeaderEdges tails heads edges (secondTail.forward w) (secondHead.forward j) := by
  intro w j
  change edges (tails.backward w) (heads.backward j) ↔
    edges (tails.backward (secondTail.forward w)) (heads.backward (secondHead.forward j))
  rw [conjugate_backward_commutes tails firstTail secondTail tailCommutes w,
    conjugate_backward_commutes heads firstHead secondHead headCommutes j]
  exact invariant _ _

abbrev EquivariantMarkedSourceHeaderGraph (owner : V → I) (required : I → Prop)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :=
  {graph : MarkedSourceHeaderGraph owner required // ∀ v i,
    graph.val.val v i ↔ graph.val.val (tailPermutation.forward v) (headPermutation.forward i)}

noncomputable def equivariantMarkedSourceHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (required : I → Prop) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) :
    FiniteListing (EquivariantMarkedSourceHeaderGraph owner required tailPermutation headPermutation) :=
  subtypeListing (markedSourceHeaderGraphListing tails heads owner required) _

def transportEquivariantMarkedSourceHeaderGraph (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantMarkedSourceHeaderGraph first leftMarks firstTail firstHead) :
    EquivariantMarkedSourceHeaderGraph second rightMarks secondTail secondHead :=
  ⟨transportMarkedSourceHeaderGraph tails heads first second owners leftMarks rightMarks marks graph.val,
    relabeled_header_edges_invariant tails heads firstTail secondTail firstHead secondHead tailCommutes headCommutes graph.property⟩

theorem transport_equivariant_marked_source_header_roundtrip (tails : LabelIso V W) (heads : LabelIso I J)
    (first : V → I) (second : W → J)
    (owners : ∀ v, heads.forward (first v) = second (tails.forward v))
    (leftMarks : I → Prop) (rightMarks : J → Prop)
    (marks : ∀ i, rightMarks (heads.forward i) ↔ leftMarks i)
    (firstTail : LabelIso V V) (secondTail : LabelIso W W)
    (firstHead : LabelIso I I) (secondHead : LabelIso J J)
    (tailCommutes : ∀ v, tails.forward (firstTail.forward v) = secondTail.forward (tails.forward v))
    (headCommutes : ∀ i, heads.forward (firstHead.forward i) = secondHead.forward (heads.forward i))
    (graph : EquivariantMarkedSourceHeaderGraph first leftMarks firstTail firstHead) :
    transportEquivariantMarkedSourceHeaderGraph tails.symm heads.symm second first
      (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead
      (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
      (conjugate_backward_commutes heads firstHead secondHead headCommutes)
      (transportEquivariantMarkedSourceHeaderGraph tails heads first second owners leftMarks rightMarks marks
        firstTail secondTail firstHead secondHead tailCommutes headCommutes graph) = graph :=
  Subtype.ext (transport_marked_source_header_graph_roundtrip tails heads first second owners leftMarks rightMarks marks graph.val)

theorem equivariant_marked_source_header_count_relabel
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
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing sourceTails sourceHeads first leftMarks firstTail firstHead⟩ =
      finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing targetTails targetHeads second rightMarks secondTail secondHead⟩ := by
  let forward := transportEquivariantMarkedSourceHeaderGraph tails heads first second owners leftMarks rightMarks marks
    firstTail secondTail firstHead secondHead tailCommutes headCommutes
  let backward := transportEquivariantMarkedSourceHeaderGraph tails.symm heads.symm second first
    (fun v => (header_owner_backward tails heads first second owners v).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) secondTail firstTail secondHead firstHead
    (conjugate_backward_commutes tails firstTail secondTail tailCommutes)
    (conjugate_backward_commutes heads firstHead secondHead headCommutes)
  apply cardinality_bijection _ _ forward backward
  · exact transport_equivariant_marked_source_header_roundtrip tails heads first second owners leftMarks rightMarks marks
      firstTail secondTail firstHead secondHead tailCommutes headCommutes
  · intro graph
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext v i
    change graph.val.val.val (tails.forward (tails.backward v)) (heads.forward (heads.backward i)) = graph.val.val.val v i
    rw [tails.right_inverse, heads.right_inverse]

def equivariantMarkedSourceLayerLabels {A : Type u} {B : Type w} {C : Type v} {D : Type z}
    (leftOwner : A → C) (rightOwner : B → D)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B) (leftHead : LabelIso C C) (rightHead : LabelIso D D) :
    LabelIso (EquivariantMarkedSourceHeaderGraph (Sum.map leftOwner rightOwner) leftSourceRequired
      (leftTail.sum rightTail) (leftHead.sum rightHead))
      (EquivariantSourceHeaderLayer leftOwner rightOwner leftTail rightTail leftHead rightHead) where
  forward := fun graph => ⟨⟨graph.val.val.val, graph.val.val.property.1, graph.val.val.property.2,
    fun i => graph.val.property (.inl i) True.intro⟩, graph.property⟩
  backward := fun graph => ⟨⟨⟨graph.val.val, graph.val.property.1, graph.val.property.2.1⟩, by
    intro i required
    cases i with
    | inl i => exact graph.val.property.2.2 i
    | inr i => exact False.elim required⟩, graph.property⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext (Subtype.ext rfl))
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem equivariant_marked_source_layer_count {A : Type u} {B : Type w} {C : Type v} {D : Type z}
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing C) (rightHeads : FiniteListing D)
    (leftOwner : A → C) (rightOwner : B → D)
    (leftTail : LabelIso A A) (rightTail : LabelIso B B) (leftHead : LabelIso C C) (rightHead : LabelIso D D) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired
      (leftTail.sum rightTail) (leftHead.sum rightHead)⟩ =
        finiteCardinality ⟨equivariantSourceHeaderLayerListing leftTails rightTails leftHeads rightHeads
          leftOwner rightOwner leftTail rightTail leftHead rightHead⟩ := by
  let labels := equivariantMarkedSourceLayerLabels leftOwner rightOwner leftTail rightTail leftHead rightHead
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal


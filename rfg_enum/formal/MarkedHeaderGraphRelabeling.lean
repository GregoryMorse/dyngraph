module
public import HeaderGraphRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z}

abbrev MarkedSourceHeaderGraph (owner : V → C) (required : C → Prop) :=
  {graph : AcyclicHeaderGraph owner // ∀ head, required head → Source (headerCondensation owner graph.val) head}

noncomputable def markedSourceHeaderGraphListing (tails : FiniteListing V) (heads : FiniteListing C)
    (owner : V → C) (required : C → Prop) : FiniteListing (MarkedSourceHeaderGraph owner required) :=
  subtypeListing (acyclicHeaderGraphListing tails heads owner) _

def transportMarkedSourceHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSourceHeaderGraph first leftMarks) : MarkedSourceHeaderGraph second rightMarks :=
  ⟨transportAcyclicHeaderGraph tails heads first second owners graph.val, by
    intro head marked
    have leftMarked : leftMarks (heads.backward head) :=
      (marks (heads.backward head)).mp ((heads.right_inverse head).symm ▸ marked)
    have source := (relabeled_header_source_iff tails heads first second owners graph.val.val
      (heads.backward head)).mpr (graph.property (heads.backward head) leftMarked)
    rw [heads.right_inverse] at source
    exact source⟩

theorem header_marks_backward (heads : LabelIso C D) (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) (head : D) :
    leftMarks (heads.backward head) ↔ rightMarks head := by
  have same := (marks (heads.backward head)).symm
  rw [heads.right_inverse] at same
  exact same

theorem transport_marked_source_header_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSourceHeaderGraph first leftMarks) :
    transportMarkedSourceHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks)
      (transportMarkedSourceHeaderGraph tails heads first second owners leftMarks rightMarks marks graph) = graph := by
  apply Subtype.ext
  exact transport_acyclic_header_graph_roundtrip tails heads first second owners graph.val

def markedSourceHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    LabelIso (MarkedSourceHeaderGraph first leftMarks) (MarkedSourceHeaderGraph second rightMarks) where
  forward := transportMarkedSourceHeaderGraph tails heads first second owners leftMarks rightMarks marks
  backward := transportMarkedSourceHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks)
  left_inverse := transport_marked_source_header_graph_roundtrip tails heads first second owners leftMarks rightMarks marks
  right_inverse := fun graph => transport_marked_source_header_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) graph

theorem marked_source_header_graph_count_relabel (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨markedSourceHeaderGraphListing sourceTails sourceHeads first leftMarks⟩ =
      finiteCardinality ⟨markedSourceHeaderGraphListing targetTails targetHeads second rightMarks⟩ :=
  cardinality_bijection _ _ (markedSourceHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).forward
    (markedSourceHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).backward
    (markedSourceHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).left_inverse
    (markedSourceHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).right_inverse

def leftSourceRequired {I : Type v} {J : Type z} : Sum I J → Prop
  | .inl _ => True
  | .inr _ => False

theorem marked_source_layer_graph_count {A : Type u} {B : Type w} {I : Type v} {J : Type z}
    (leftTails : FiniteListing A) (rightTails : FiniteListing B)
    (leftHeads : FiniteListing I) (rightHeads : FiniteListing J)
    (leftOwner : A → I) (rightOwner : B → J) :
    finiteCardinality ⟨markedSourceHeaderGraphListing (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing rightTails rightHeads rightOwner⟩ *
        2 ^ (leftTails.elements.length * rightHeads.elements.length) := by
  have counted := cardinality_bijection
    ⟨markedSourceHeaderGraphListing (sumListing leftTails rightTails)
      (sumListing leftHeads rightHeads) (Sum.map leftOwner rightOwner) leftSourceRequired⟩
    ⟨sourceHeaderLayerListing leftTails rightTails leftHeads rightHeads leftOwner rightOwner⟩
    (fun graph => ⟨graph.val.val, graph.val.property.1, graph.val.property.2,
      fun head => graph.property (.inl head) True.intro⟩)
    (fun graph => ⟨⟨graph.val, graph.property.1, graph.property.2.1⟩, by
      intro head required
      cases head with
      | inl head => exact graph.property.2.2 head
      | inr head => exact False.elim required⟩)
    (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext rfl)
  exact counted.trans (header_source_layer_graph_count leftTails rightTails leftHeads rightHeads leftOwner rightOwner)

end ReducibleFlow.Formal


module
public import HeaderSinkLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z}

theorem relabeled_header_sink_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (edges : V → C → Prop) (head : C) :
    Sink (headerCondensation second (relabeledHeaderEdges tails heads edges)) (heads.forward head) ↔
      Sink (headerCondensation first edges) head := by
  rw [relabeled_header_condensation tails heads first second owners]
  constructor
  · intro sink target edge
    apply sink (heads.forward target)
    change headerCondensation first edges (heads.backward (heads.forward head))
      (heads.backward (heads.forward target))
    rw [heads.left_inverse, heads.left_inverse]
    exact edge
  · intro sink target edge
    apply sink (heads.backward target)
    change headerCondensation first edges (heads.backward (heads.forward head)) (heads.backward target) at edge
    rw [heads.left_inverse] at edge
    exact edge

def transportMarkedSinkHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSinkHeaderGraph first leftMarks) : MarkedSinkHeaderGraph second rightMarks :=
  ⟨transportAcyclicHeaderGraph tails heads first second owners graph.val, by
    intro head mark
    have originalMark : leftMarks (heads.backward head) :=
      (marks (heads.backward head)).mp ((heads.right_inverse head).symm ▸ mark)
    have originalSink := graph.property (heads.backward head) originalMark
    have targetSink := (relabeled_header_sink_iff tails heads first second owners graph.val.val (heads.backward head)).mpr originalSink
    exact heads.right_inverse head ▸ targetSink⟩

theorem transport_marked_sink_header_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSinkHeaderGraph first leftMarks) :
    transportMarkedSinkHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      rightMarks leftMarks (fun head => by
        have same := marks (heads.backward head)
        rw [heads.right_inverse] at same
        exact same.symm)
      (transportMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks graph) = graph :=
  Subtype.ext (transport_acyclic_header_graph_roundtrip tails heads first second owners graph.val)

def markedSinkHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    LabelIso (MarkedSinkHeaderGraph first leftMarks) (MarkedSinkHeaderGraph second rightMarks) where
  forward := transportMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks
  backward := transportMarkedSinkHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
    rightMarks leftMarks (fun head => by
      have same := marks (heads.backward head)
      rw [heads.right_inverse] at same
      exact same.symm)
  left_inverse := transport_marked_sink_header_graph_roundtrip tails heads first second owners leftMarks rightMarks marks
  right_inverse := fun graph => transport_marked_sink_header_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
    rightMarks leftMarks (fun head => by
      have same := marks (heads.backward head)
      rw [heads.right_inverse] at same
      exact same.symm) graph

theorem marked_sink_header_graph_count_relabel (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨markedSinkHeaderGraphListing sourceTails sourceHeads first leftMarks⟩ =
      finiteCardinality ⟨markedSinkHeaderGraphListing targetTails targetHeads second rightMarks⟩ :=
  cardinality_bijection _ _
    (markedSinkHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).forward
    (markedSinkHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).backward
    (markedSinkHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).left_inverse
    (markedSinkHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).right_inverse

end ReducibleFlow.Formal


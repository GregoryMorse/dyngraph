module
public import MarkedSinkPoolGraphs
public import PoolHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z} {P : Type p}

def transportMarkedSinkPoolGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSinkPoolHeaderGraph P first leftMarks) : MarkedSinkPoolHeaderGraph P second rightMarks :=
  (transportMarkedSinkHeaderGraph tails heads first second owners leftMarks rightMarks marks graph.fst,
    relabeledPoolFeeds heads graph.snd)

theorem transport_marked_sink_pool_reached_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSinkPoolHeaderGraph P first leftMarks) (head : C) :
    PoolHeaderReached (forgetMarkedSinkPoolGraph
      (transportMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks graph)) (heads.forward head) ↔
      PoolHeaderReached (forgetMarkedSinkPoolGraph graph) head :=
  transport_pool_header_reached_iff tails heads first second owners (forgetMarkedSinkPoolGraph graph) head

theorem transport_marked_sink_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : MarkedSinkPoolHeaderGraph P first leftMarks) :
    transportMarkedSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks)
      (transportMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks graph) = graph := by
  apply Prod.ext
  · exact transport_marked_sink_header_graph_roundtrip tails heads first second owners leftMarks rightMarks marks graph.fst
  · funext pool head
    change graph.snd pool (heads.backward (heads.forward head)) = graph.snd pool head
    rw [heads.left_inverse]

def markedSinkPoolGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    LabelIso (MarkedSinkPoolHeaderGraph P first leftMarks) (MarkedSinkPoolHeaderGraph P second rightMarks) where
  forward := transportMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks
  backward := transportMarkedSinkPoolGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks)
  left_inverse := transport_marked_sink_pool_graph_roundtrip tails heads first second owners leftMarks rightMarks marks
  right_inverse := fun graph => transport_marked_sink_pool_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) graph

def transportReachableMarkedSinkPoolGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ReachableMarkedSinkPoolHeaderGraph P first leftMarks) : ReachableMarkedSinkPoolHeaderGraph P second rightMarks :=
  ⟨transportMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks graph.val, fun head => by
    have reached := (transport_marked_sink_pool_reached_iff tails heads first second owners leftMarks rightMarks marks
      graph.val (heads.backward head)).mpr (graph.property _)
    rw [heads.right_inverse] at reached
    exact reached⟩

theorem transport_reachable_marked_sink_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ReachableMarkedSinkPoolHeaderGraph P first leftMarks) :
    transportReachableMarkedSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks)
      (transportReachableMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks graph) = graph :=
  Subtype.ext (transport_marked_sink_pool_graph_roundtrip tails heads first second owners leftMarks rightMarks marks graph.val)

def reachableMarkedSinkPoolGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    LabelIso (ReachableMarkedSinkPoolHeaderGraph P first leftMarks) (ReachableMarkedSinkPoolHeaderGraph P second rightMarks) where
  forward := transportReachableMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks
  backward := transportReachableMarkedSinkPoolGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks)
  left_inverse := transport_reachable_marked_sink_pool_graph_roundtrip tails heads first second owners leftMarks rightMarks marks
  right_inverse := fun graph => transport_reachable_marked_sink_pool_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) graph

def transportExactMarkedSinkPoolGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (leftRequired : C → Prop) (rightRequired : D → Prop)
    (required : ∀ head, rightRequired (heads.forward head) ↔ leftRequired head)
    (graph : ExactMarkedSinkPoolHeaderGraph P first leftMarks leftRequired) :
    ExactMarkedSinkPoolHeaderGraph P second rightMarks rightRequired :=
  ⟨transportMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks graph.val, fun head => by
    have reached := (transport_marked_sink_pool_reached_iff tails heads first second owners leftMarks rightMarks marks
      graph.val (heads.backward head)).trans
      ((graph.property (heads.backward head)).trans (required (heads.backward head)).symm)
    rw [heads.right_inverse] at reached
    exact reached⟩

theorem transport_exact_marked_sink_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (leftRequired : C → Prop) (rightRequired : D → Prop)
    (required : ∀ head, rightRequired (heads.forward head) ↔ leftRequired head)
    (graph : ExactMarkedSinkPoolHeaderGraph P first leftMarks leftRequired) :
    transportExactMarkedSinkPoolGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks) rightRequired leftRequired
      (header_marks_backward heads leftRequired rightRequired required)
      (transportExactMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks leftRequired rightRequired required graph) = graph :=
  Subtype.ext (transport_marked_sink_pool_graph_roundtrip tails heads first second owners leftMarks rightMarks marks graph.val)

def exactMarkedSinkPoolGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (leftRequired : C → Prop) (rightRequired : D → Prop)
    (required : ∀ head, rightRequired (heads.forward head) ↔ leftRequired head) :
    LabelIso (ExactMarkedSinkPoolHeaderGraph P first leftMarks leftRequired)
      (ExactMarkedSinkPoolHeaderGraph P second rightMarks rightRequired) where
  forward := transportExactMarkedSinkPoolGraph tails heads first second owners leftMarks rightMarks marks leftRequired rightRequired required
  backward := transportExactMarkedSinkPoolGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) rightRequired leftRequired
    (header_marks_backward heads leftRequired rightRequired required)
  left_inverse := transport_exact_marked_sink_pool_graph_roundtrip tails heads first second owners
    leftMarks rightMarks marks leftRequired rightRequired required
  right_inverse := fun graph => transport_exact_marked_sink_pool_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) rightRequired leftRequired
    (header_marks_backward heads leftRequired rightRequired required) graph

theorem marked_sink_pool_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨markedSinkPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks⟩ =
      finiteCardinality ⟨markedSinkPoolHeaderGraphListing pools targetTails targetHeads second rightMarks⟩ :=
  cardinality_bijection _ _ (markedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).forward
    (markedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).backward
    (markedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).left_inverse
    (markedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).right_inverse

theorem reachable_marked_sink_pool_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks⟩ =
      finiteCardinality ⟨reachableMarkedSinkPoolHeaderGraphListing pools targetTails targetHeads second rightMarks⟩ :=
  cardinality_bijection _ _ (reachableMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).forward
    (reachableMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).backward
    (reachableMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).left_inverse
    (reachableMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks).right_inverse

theorem exact_marked_sink_pool_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (leftRequired : C → Prop) (rightRequired : D → Prop)
    (required : ∀ head, rightRequired (heads.forward head) ↔ leftRequired head) :
    finiteCardinality ⟨exactMarkedSinkPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks leftRequired⟩ =
      finiteCardinality ⟨exactMarkedSinkPoolHeaderGraphListing pools targetTails targetHeads second rightMarks rightRequired⟩ :=
  cardinality_bijection _ _
    (exactMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks leftRequired rightRequired required).forward
    (exactMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks leftRequired rightRequired required).backward
    (exactMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks leftRequired rightRequired required).left_inverse
    (exactMarkedSinkPoolGraphLabels tails heads first second owners leftMarks rightMarks marks leftRequired rightRequired required).right_inverse

end ReducibleFlow.Formal


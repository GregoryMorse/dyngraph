module
public import PoolHeaderGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w v z p
variable {V : Type u} {W : Type w} {C : Type v} {D : Type z} {P : Type p}

def relabeledPoolFeeds (heads : LabelIso C D) (feeds : P → C → Prop) (pool : P) (head : D) : Prop :=
  feeds pool (heads.backward head)

theorem transported_pool_reached_iff (heads : LabelIso C D) (edges : C → C → Prop)
    (feeds : P → C → Prop) (head : C) :
    PoolReached (transportedRelation heads edges) (relabeledPoolFeeds heads feeds) (heads.forward head) ↔
      PoolReached edges feeds head := by
  constructor
  · intro ⟨pool, start, feed, path⟩
    have original := reach_map heads.backward (fun _ _ edge => edge) path
    rw [heads.left_inverse] at original
    exact ⟨pool, heads.backward start, feed, original⟩
  · intro ⟨pool, start, feed, path⟩
    refine ⟨pool, heads.forward start, ?_, (iso_reach_iff (transportedRelationIso heads edges)).mp path⟩
    change feeds pool (heads.backward (heads.forward start))
    rw [heads.left_inverse]
    exact feed

def transportPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : PoolHeaderGraph P first) : PoolHeaderGraph P second :=
  (transportAcyclicHeaderGraph tails heads first second owners graph.fst, relabeledPoolFeeds heads graph.snd)

theorem transport_pool_header_reached_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : PoolHeaderGraph P first) (head : C) :
    PoolHeaderReached (transportPoolHeaderGraph tails heads first second owners graph) (heads.forward head) ↔
      PoolHeaderReached graph head := by
  unfold PoolHeaderReached transportPoolHeaderGraph
  change PoolReached (headerCondensation second (relabeledHeaderEdges tails heads graph.fst.val))
    (relabeledPoolFeeds heads graph.snd) (heads.forward head) ↔ _
  rw [relabeled_header_condensation tails heads first second owners]
  exact transported_pool_reached_iff heads _ graph.snd head

theorem transport_pool_header_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : PoolHeaderGraph P first) :
    transportPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (transportPoolHeaderGraph tails heads first second owners graph) = graph := by
  apply Prod.ext
  · exact transport_acyclic_header_graph_roundtrip tails heads first second owners graph.fst
  · funext pool head
    change graph.snd pool (heads.backward (heads.forward head)) = graph.snd pool head
    rw [heads.left_inverse]

def transportReachablePoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : ReachablePoolHeaderGraph P first) : ReachablePoolHeaderGraph P second :=
  ⟨transportPoolHeaderGraph tails heads first second owners graph.val, fun head => by
    have reached := (transport_pool_header_reached_iff tails heads first second owners graph.val
      (heads.backward head)).mpr (graph.property _)
    rw [heads.right_inverse] at reached
    exact reached⟩

theorem transport_reachable_pool_header_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : ReachablePoolHeaderGraph P first) :
    transportReachablePoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (transportReachablePoolHeaderGraph tails heads first second owners graph) = graph :=
  Subtype.ext (transport_pool_header_graph_roundtrip tails heads first second owners graph.val)

def reachablePoolHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) :
    LabelIso (ReachablePoolHeaderGraph P first) (ReachablePoolHeaderGraph P second) where
  forward := transportReachablePoolHeaderGraph tails heads first second owners
  backward := transportReachablePoolHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
  left_inverse := transport_reachable_pool_header_graph_roundtrip tails heads first second owners
  right_inverse := fun graph => transport_reachable_pool_header_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) graph

def transportExactPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ExactPoolHeaderGraph P first leftMarks) : ExactPoolHeaderGraph P second rightMarks :=
  ⟨transportPoolHeaderGraph tails heads first second owners graph.val, fun head => by
    have reached := (transport_pool_header_reached_iff tails heads first second owners graph.val (heads.backward head)).trans
      ((graph.property (heads.backward head)).trans (marks (heads.backward head)).symm)
    rw [heads.right_inverse] at reached
    exact reached⟩

theorem transport_exact_pool_header_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ExactPoolHeaderGraph P first leftMarks) :
    transportExactPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks)
      (transportExactPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks graph) = graph :=
  Subtype.ext (transport_pool_header_graph_roundtrip tails heads first second owners graph.val)

def exactPoolHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    LabelIso (ExactPoolHeaderGraph P first leftMarks) (ExactPoolHeaderGraph P second rightMarks) where
  forward := transportExactPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
  backward := transportExactPoolHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks)
  left_inverse := transport_exact_pool_header_graph_roundtrip tails heads first second owners leftMarks rightMarks marks
  right_inverse := fun graph => transport_exact_pool_header_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) graph

theorem reachable_pool_header_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) :
    finiteCardinality ⟨reachablePoolHeaderGraphListing pools sourceTails sourceHeads first⟩ =
      finiteCardinality ⟨reachablePoolHeaderGraphListing pools targetTails targetHeads second⟩ :=
  cardinality_bijection _ _ (reachablePoolHeaderGraphLabels tails heads first second owners).forward
    (reachablePoolHeaderGraphLabels tails heads first second owners).backward
    (reachablePoolHeaderGraphLabels tails heads first second owners).left_inverse
    (reachablePoolHeaderGraphLabels tails heads first second owners).right_inverse

theorem exact_pool_header_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨exactPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks⟩ =
      finiteCardinality ⟨exactPoolHeaderGraphListing pools targetTails targetHeads second rightMarks⟩ :=
  cardinality_bijection _ _ (exactPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).forward
    (exactPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).backward
    (exactPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).left_inverse
    (exactPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).right_inverse

end ReducibleFlow.Formal


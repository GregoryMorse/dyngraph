module
public import SinkCoReachLayerCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z p
variable {V : Type u} {W : Type v} {C : Type w} {D : Type z} {P : Type p}

def relabeledSinkMarks (tails : LabelIso V W) (marks : V → Prop) (tail : W) : Prop := marks (tails.backward tail)

theorem relabeled_header_sink_targets (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) (marks : V → Prop) :
    headerSinkTargets second (relabeledSinkMarks tails marks) =
      fun head => headerSinkTargets first marks (heads.backward head) := by
  funext head
  apply propext
  constructor
  · intro ⟨tail, same, marked⟩
    exact ⟨tails.backward tail, (header_owner_backward tails heads first second owners tail).trans
      (congrArg heads.backward same), marked⟩
  · intro ⟨tail, same, marked⟩
    refine ⟨tails.forward tail, (owners tail).symm.trans
      ((congrArg heads.forward same).trans (heads.right_inverse head)), ?_⟩
    change marks (tails.backward (tails.forward tail))
    rw [tails.left_inverse]
    exact marked

theorem transported_reaches_selected_iff (heads : LabelIso C D) (edges : C → C → Prop)
    (selected : C → Prop) (head : C) :
    ReachesSelected (transportedRelation heads edges) (fun target => selected (heads.backward target))
      (heads.forward head) ↔ ReachesSelected edges selected head := by
  constructor
  · intro ⟨target, chosen, path⟩
    have original := reach_map heads.backward (fun _ _ edge => edge) path
    rw [heads.left_inverse] at original
    exact ⟨heads.backward target, chosen, original⟩
  · intro ⟨target, chosen, path⟩
    refine ⟨heads.forward target, ?_, (iso_reach_iff (transportedRelationIso heads edges)).mp path⟩
    change selected (heads.backward (heads.forward target))
    rw [heads.left_inverse]
    exact chosen

def transportReachableSinkPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : ReachableSinkPoolHeaderGraph P first) : ReachableSinkPoolHeaderGraph P second :=
  (transportReachablePoolHeaderGraph tails heads first second owners graph.fst, relabeledSinkMarks tails graph.snd)

theorem transport_sink_pool_co_reached_iff (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : ReachableSinkPoolHeaderGraph P first) (head : C) :
    SinkPoolCoReached (transportReachableSinkPoolHeaderGraph tails heads first second owners graph) (heads.forward head) ↔
      SinkPoolCoReached graph head := by
  change ReachesSelected (headerCondensation second (relabeledHeaderEdges tails heads graph.fst.val.fst.val))
    (headerSinkTargets second (relabeledSinkMarks tails graph.snd)) (heads.forward head) ↔ _
  rw [relabeled_header_condensation tails heads first second owners,
    relabeled_header_sink_targets tails heads first second owners]
  exact transported_reaches_selected_iff heads _ _ head

theorem transport_reachable_sink_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : ReachableSinkPoolHeaderGraph P first) :
    transportReachableSinkPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (transportReachableSinkPoolHeaderGraph tails heads first second owners graph) = graph := by
  apply Prod.ext
  · exact transport_reachable_pool_header_graph_roundtrip tails heads first second owners graph.fst
  · funext tail
    change graph.snd (tails.backward (tails.forward tail)) = graph.snd tail
    rw [tails.left_inverse]

def transportCoReachSinkPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : CoReachSinkPoolHeaderGraph P first) : CoReachSinkPoolHeaderGraph P second :=
  ⟨transportReachableSinkPoolHeaderGraph tails heads first second owners graph.val, fun head => by
    have reached := (transport_sink_pool_co_reached_iff tails heads first second owners graph.val (heads.backward head)).mpr
      (graph.property (heads.backward head))
    rw [heads.right_inverse] at reached
    exact reached⟩

theorem transport_co_reach_sink_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (graph : CoReachSinkPoolHeaderGraph P first) :
    transportCoReachSinkPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm)
      (transportCoReachSinkPoolHeaderGraph tails heads first second owners graph) = graph :=
  Subtype.ext (transport_reachable_sink_pool_graph_roundtrip tails heads first second owners graph.val)

def coReachSinkPoolHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) :
    LabelIso (CoReachSinkPoolHeaderGraph P first) (CoReachSinkPoolHeaderGraph P second) where
  forward := transportCoReachSinkPoolHeaderGraph tails heads first second owners
  backward := transportCoReachSinkPoolHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm)
  left_inverse := transport_co_reach_sink_pool_graph_roundtrip tails heads first second owners
  right_inverse := fun graph => transport_co_reach_sink_pool_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) graph

def transportExactCoReachSinkPoolHeaderGraph (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ExactCoReachSinkPoolHeaderGraph P first leftMarks) : ExactCoReachSinkPoolHeaderGraph P second rightMarks :=
  ⟨transportReachableSinkPoolHeaderGraph tails heads first second owners graph.val, fun head => by
    have reached := (transport_sink_pool_co_reached_iff tails heads first second owners graph.val (heads.backward head)).trans
      ((graph.property (heads.backward head)).trans (marks (heads.backward head)).symm)
    rw [heads.right_inverse] at reached
    exact reached⟩

theorem transport_exact_co_reach_sink_pool_graph_roundtrip (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head)
    (graph : ExactCoReachSinkPoolHeaderGraph P first leftMarks) :
    transportExactCoReachSinkPoolHeaderGraph tails.symm heads.symm second first
      (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
      (header_marks_backward heads leftMarks rightMarks marks)
      (transportExactCoReachSinkPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks graph) = graph :=
  Subtype.ext (transport_reachable_sink_pool_graph_roundtrip tails heads first second owners graph.val)

def exactCoReachSinkPoolHeaderGraphLabels (tails : LabelIso V W) (heads : LabelIso C D)
    (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    LabelIso (ExactCoReachSinkPoolHeaderGraph P first leftMarks) (ExactCoReachSinkPoolHeaderGraph P second rightMarks) where
  forward := transportExactCoReachSinkPoolHeaderGraph tails heads first second owners leftMarks rightMarks marks
  backward := transportExactCoReachSinkPoolHeaderGraph tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks)
  left_inverse := transport_exact_co_reach_sink_pool_graph_roundtrip tails heads first second owners leftMarks rightMarks marks
  right_inverse := fun graph => transport_exact_co_reach_sink_pool_graph_roundtrip tails.symm heads.symm second first
    (fun tail => (header_owner_backward tails heads first second owners tail).symm) rightMarks leftMarks
    (header_marks_backward heads leftMarks rightMarks marks) graph

theorem co_reach_sink_pool_header_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail)) :
    finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools sourceTails sourceHeads first⟩ =
      finiteCardinality ⟨coReachSinkPoolHeaderGraphListing pools targetTails targetHeads second⟩ :=
  cardinality_bijection _ _ (coReachSinkPoolHeaderGraphLabels tails heads first second owners).forward
    (coReachSinkPoolHeaderGraphLabels tails heads first second owners).backward
    (coReachSinkPoolHeaderGraphLabels tails heads first second owners).left_inverse
    (coReachSinkPoolHeaderGraphLabels tails heads first second owners).right_inverse

theorem exact_co_reach_sink_pool_header_graph_count_relabel (pools : FiniteListing P)
    (sourceTails : FiniteListing V) (targetTails : FiniteListing W)
    (sourceHeads : FiniteListing C) (targetHeads : FiniteListing D)
    (tails : LabelIso V W) (heads : LabelIso C D) (first : V → C) (second : W → D)
    (owners : ∀ tail, heads.forward (first tail) = second (tails.forward tail))
    (leftMarks : C → Prop) (rightMarks : D → Prop)
    (marks : ∀ head, rightMarks (heads.forward head) ↔ leftMarks head) :
    finiteCardinality ⟨exactCoReachSinkPoolHeaderGraphListing pools sourceTails sourceHeads first leftMarks⟩ =
      finiteCardinality ⟨exactCoReachSinkPoolHeaderGraphListing pools targetTails targetHeads second rightMarks⟩ :=
  cardinality_bijection _ _ (exactCoReachSinkPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).forward
    (exactCoReachSinkPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).backward
    (exactCoReachSinkPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).left_inverse
    (exactCoReachSinkPoolHeaderGraphLabels tails heads first second owners leftMarks rightMarks marks).right_inverse

end ReducibleFlow.Formal


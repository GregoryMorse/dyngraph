module
public import CoReachHeaderLayers
public import ExactReachabilityMarks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v} {P : Type p}

def headerSinkTargets (owner : V → C) (sinks : V → Prop) (head : C) : Prop :=
  ∃ tail, owner tail = head ∧ sinks tail

abbrev ReachableSinkPoolHeaderGraph (P : Type p) (owner : V → C) :=
  ReachablePoolHeaderGraph P owner × (V → Prop)

def SinkPoolCoReached {owner : V → C} (graph : ReachableSinkPoolHeaderGraph P owner) (head : C) : Prop :=
  HeaderCoReaches owner graph.fst.val.fst.val (headerSinkTargets owner graph.snd) head

abbrev CoReachSinkPoolHeaderGraph (P : Type p) (owner : V → C) :=
  {graph : ReachableSinkPoolHeaderGraph P owner // ∀ head, SinkPoolCoReached graph head}

abbrev ExactCoReachSinkPoolHeaderGraph (P : Type p) (owner : V → C) (required : C → Prop) :=
  {graph : ReachableSinkPoolHeaderGraph P owner // ∀ head, SinkPoolCoReached graph head ↔ required head}

noncomputable def reachableSinkPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) : FiniteListing (ReachableSinkPoolHeaderGraph P owner) :=
  productListing (reachablePoolHeaderGraphListing pools tails heads owner)
    (predicateListing tails.elements tails.complete)

noncomputable def coReachSinkPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) : FiniteListing (CoReachSinkPoolHeaderGraph P owner) :=
  subtypeListing (reachableSinkPoolHeaderGraphListing pools tails heads owner) _

noncomputable def exactCoReachSinkPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (required : C → Prop) :
    FiniteListing (ExactCoReachSinkPoolHeaderGraph P owner required) :=
  subtypeListing (reachableSinkPoolHeaderGraphListing pools tails heads owner) _

theorem reachable_sink_pool_header_graph_count (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) :
    finiteCardinality ⟨reachableSinkPoolHeaderGraphListing pools tails heads owner⟩ =
      finiteCardinality ⟨reachablePoolHeaderGraphListing pools tails heads owner⟩ * 2 ^ tails.elements.length := by
  rw [cardinality_product ⟨reachablePoolHeaderGraphListing pools tails heads owner⟩
    ⟨predicateListing tails.elements tails.complete⟩,
    cardinality_predicates tails ⟨predicateListing tails.elements tails.complete⟩]

abbrev SinkPoolCoReachedMarks (P : Type p) (owner : V → C) :=
  Sigma (fun required : C → Prop => ExactCoReachSinkPoolHeaderGraph P owner required)

def sinkPoolGraphToCoReachedMarks {owner : V → C} (graph : ReachableSinkPoolHeaderGraph P owner) :
    SinkPoolCoReachedMarks P owner :=
  ⟨SinkPoolCoReached graph, ⟨graph, fun _ => Iff.rfl⟩⟩

def coReachedMarksToSinkPoolGraph {owner : V → C} (data : SinkPoolCoReachedMarks P owner) :
    ReachableSinkPoolHeaderGraph P owner := data.snd.val

theorem sink_pool_graph_co_reached_marks_roundtrip {owner : V → C} (graph : ReachableSinkPoolHeaderGraph P owner) :
    coReachedMarksToSinkPoolGraph (sinkPoolGraphToCoReachedMarks graph) = graph := rfl

theorem co_reached_marks_sink_pool_graph_roundtrip {owner : V → C} (data : SinkPoolCoReachedMarks P owner) :
    sinkPoolGraphToCoReachedMarks (coReachedMarksToSinkPoolGraph data) = data := by
  rcases data with ⟨required, graph, exactCo⟩
  have same : SinkPoolCoReached graph = required := funext (fun head => propext (exactCo head))
  cases same
  rfl

theorem sink_pool_graph_exact_co_reached_mark_sum (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) :
    finiteCardinality ⟨reachableSinkPoolHeaderGraphListing pools tails heads owner⟩ =
      ((predicateListing heads.elements heads.complete).elements.map (fun required =>
        finiteCardinality ⟨exactCoReachSinkPoolHeaderGraphListing pools tails heads owner required⟩)).sum := by
  let marks := predicateListing heads.elements heads.complete
  let data := sigmaListing marks (exactCoReachSinkPoolHeaderGraphListing pools tails heads owner)
  have counted := cardinality_bijection ⟨reachableSinkPoolHeaderGraphListing pools tails heads owner⟩ ⟨data⟩
    sinkPoolGraphToCoReachedMarks coReachedMarksToSinkPoolGraph sink_pool_graph_co_reached_marks_roundtrip
    co_reached_marks_sink_pool_graph_roundtrip
  exact counted.trans (cardinality_sigma marks
    (fun required => ⟨exactCoReachSinkPoolHeaderGraphListing pools tails heads owner required⟩) ⟨data⟩)

theorem sink_pool_mark_is_co_reached {owner : V → C} (graph : ReachableSinkPoolHeaderGraph P owner) (tail : V)
    (marked : graph.snd tail) : SinkPoolCoReached graph (owner tail) :=
  reaches_selected_self ⟨tail, rfl, marked⟩

theorem exact_sink_pool_unmarked_outside {owner : V → C} {required : C → Prop}
    (graph : ExactCoReachSinkPoolHeaderGraph P owner required) (tail : V) (outside : ¬ required (owner tail)) :
    ¬ graph.val.snd tail :=
  fun mark => outside ((graph.property (owner tail)).mp (sink_pool_mark_is_co_reached graph.val tail mark))

theorem exact_sink_pool_no_incoming {owner : V → C} {required : C → Prop}
    (graph : ExactCoReachSinkPoolHeaderGraph P owner required) (tail : V) (head : C)
    (outside : ¬ required (owner tail)) (member : required head) : ¬ graph.val.fst.val.fst.val tail head := by
  apply co_reaching_header_no_incoming
    (selected := headerSinkTargets owner graph.val.snd)
  · exact fun reached => outside ((graph.property (owner tail)).mp reached)
  · exact (graph.property head).mpr member

end ReducibleFlow.Formal


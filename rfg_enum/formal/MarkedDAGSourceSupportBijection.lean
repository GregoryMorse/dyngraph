module
public import MarkedDAGLayerWeightedCounts
public import IsolatedMarkedDAGCounts
public import DAGSourceSupportBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev MarkedSourceSupportedDAG (V : Type u) (r : V) (selected : V → Prop) :=
  {graph : SourceSupportedDAG V selected // Sink graph.val.val r}

abbrev MarkedDAGSourceSupports (V : Type u) (r : V) :=
  Sigma (fun selected : V → Prop => MarkedSourceSupportedDAG V r selected)

def markedDAGSourceSupportEncode (r : V) (graph : MarkedSinkDAG V r) : MarkedDAGSourceSupports V r :=
  ⟨Source graph.val.val, ⟨⟨graph.val, rfl⟩, graph.property⟩⟩

def markedDAGSourceSupportDecode (r : V) (data : MarkedDAGSourceSupports V r) : MarkedSinkDAG V r :=
  ⟨data.snd.val.val, data.snd.property⟩

theorem marked_dag_source_support_decode_encode (r : V) (graph : MarkedSinkDAG V r) :
    markedDAGSourceSupportDecode r (markedDAGSourceSupportEncode r graph) = graph := rfl

theorem marked_dag_source_support_encode_decode (r : V) (data : MarkedDAGSourceSupports V r) :
    markedDAGSourceSupportEncode r (markedDAGSourceSupportDecode r data) = data := by
  rcases data with ⟨selected, ⟨graph, same⟩, sink⟩
  cases same
  rfl

def markedDAGSourceSupportLabels (V : Type u) (r : V) :
    LabelIso (MarkedSinkDAG V r) (MarkedDAGSourceSupports V r) where
  forward := markedDAGSourceSupportEncode r
  backward := markedDAGSourceSupportDecode r
  left_inverse := marked_dag_source_support_decode_encode r
  right_inverse := marked_dag_source_support_encode_decode r

noncomputable def markedSourceSupportedDAGListing (vertices : FiniteListing V) (r : V) (selected : V → Prop) :
    FiniteListing (MarkedSourceSupportedDAG V r selected) :=
  subtypeListing (sourceSupportedDAGListing vertices selected) _

noncomputable def markedDAGSourceSupportsListing (vertices : FiniteListing V) (r : V) :
    FiniteListing (MarkedDAGSourceSupports V r) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (markedSourceSupportedDAGListing vertices r)

theorem marked_dag_source_support_integer_sum (vertices : FiniteListing V) (r : V)
    (weight : MarkedSinkDAG V r → Int) :
    ((markedSinkDAGListing vertices r).elements.map weight).sum =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        ((markedSourceSupportedDAGListing vertices r selected).elements.map (fun graph =>
          weight ⟨graph.val.val, graph.property⟩)).sum)).sum := by
  have tagged := weighted_sum_relabel_integer (markedSinkDAGListing vertices r)
    (markedDAGSourceSupportsListing vertices r) (markedDAGSourceSupportLabels V r)
    weight (fun data => weight (markedDAGSourceSupportDecode r data)) (fun _ => rfl)
  refine tagged.trans ?_
  unfold markedDAGSourceSupportsListing
  exact weighted_sigma_sum_integer _ _ _

theorem predicate_split_outside_mark (selected : V → Prop) (r : V) (outside : ¬ selected r) :
    (predicateLabelIso selected).forward r = .inr ⟨r, outside⟩ := by
  change predicateSplit selected r = _
  unfold predicateSplit
  rw [dif_neg outside]

noncomputable def markedSourceSupportToExactLayer (selected : V → Prop) (r : V) (outside : ¬ selected r)
    (graph : MarkedSourceSupportedDAG V r selected) :
    ExactMarkedSourceLayerGraph {v // selected v} {v // ¬ selected v} ⟨r, outside⟩ :=
  ⟨sourceSupportToExactLayer selected graph.val, by
    have sink := (iso_sink_iff (transportedRelationIso (predicateLabelIso selected) graph.val.val.val) r).mp
      graph.property
    change Sink (transportedRelation (predicateLabelIso selected) graph.val.val.val)
      ((predicateLabelIso selected).forward r) at sink
    rw [predicate_split_outside_mark selected r outside] at sink
    exact sink⟩

noncomputable def exactMarkedLayerToSourceSupport (selected : V → Prop) (r : V) (outside : ¬ selected r)
    (graph : ExactMarkedSourceLayerGraph {v // selected v} {v // ¬ selected v} ⟨r, outside⟩) :
    MarkedSourceSupportedDAG V r selected :=
  ⟨exactLayerToSourceSupport selected graph.val, by
    have sink := (iso_sink_iff (transportedRelationIso (predicateLabelIso selected).symm graph.val.val)
      (.inr ⟨r, outside⟩)).mp graph.property
    exact sink⟩

theorem marked_source_support_layer_source_support (selected : V → Prop) (r : V) (outside : ¬ selected r)
    (graph : MarkedSourceSupportedDAG V r selected) :
    exactMarkedLayerToSourceSupport selected r outside (markedSourceSupportToExactLayer selected r outside graph) =
      graph := Subtype.ext (source_support_exact_layer_source_support selected graph.val)

theorem exact_marked_layer_source_support_layer (selected : V → Prop) (r : V) (outside : ¬ selected r)
    (graph : ExactMarkedSourceLayerGraph {v // selected v} {v // ¬ selected v} ⟨r, outside⟩) :
    markedSourceSupportToExactLayer selected r outside (exactMarkedLayerToSourceSupport selected r outside graph) =
      graph := Subtype.ext (exact_layer_source_support_exact_layer selected graph.val)

noncomputable def markedSourceSupportExactLayerLabels (selected : V → Prop) (r : V) (outside : ¬ selected r) :
    LabelIso (MarkedSourceSupportedDAG V r selected)
      (ExactMarkedSourceLayerGraph {v // selected v} {v // ¬ selected v} ⟨r, outside⟩) where
  forward := markedSourceSupportToExactLayer selected r outside
  backward := exactMarkedLayerToSourceSupport selected r outside
  left_inverse := marked_source_support_layer_source_support selected r outside
  right_inverse := exact_marked_layer_source_support_layer selected r outside

theorem marked_source_support_layer_sink_count (vertices : FiniteListing V) (selected : V → Prop)
    (r : V) (outside : ¬ selected r) (graph : MarkedSourceSupportedDAG V r selected) :
    selectionSize vertices.elements (Sink graph.val.val.val) =
      selectionSize (sumListing (subtypeListing vertices selected)
        (subtypeListing vertices (fun v => ¬ selected v))).elements
          (Sink (markedSourceSupportToExactLayer selected r outside graph).val.val) :=
  transported_dag_sink_count vertices _ (predicateLabelIso selected) graph.val.val

theorem marked_source_support_layer_indegree (vertices : FiniteListing V) (selected : V → Prop)
    (r : V) (outside : ¬ selected r) (graph : MarkedSourceSupportedDAG V r selected) :
    graphInDegree vertices graph.val.val.val r =
      graphInDegree (sumListing (subtypeListing vertices selected)
        (subtypeListing vertices (fun v => ¬ selected v)))
          (markedSourceSupportToExactLayer selected r outside graph).val.val (.inr ⟨r, outside⟩) := by
  have count := transported_dag_mark_indegree vertices
    (sumListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v)))
    (predicateLabelIso selected) graph.val.val r
  rw [predicate_split_outside_mark selected r outside] at count
  exact count

theorem marked_source_support_layer_monopoly (vertices : FiniteListing V) (selected : V → Prop)
    (r : V) (outside : ¬ selected r) (graph : MarkedSourceSupportedDAG V r selected) :
    graphMonopolyCount vertices graph.val.val.val r =
      graphMonopolyCount (sumListing (subtypeListing vertices selected)
        (subtypeListing vertices (fun v => ¬ selected v)))
          (markedSourceSupportToExactLayer selected r outside graph).val.val (.inr ⟨r, outside⟩) := by
  have count := transported_dag_mark_monopoly_count vertices
    (sumListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v)))
    (predicateLabelIso selected) graph.val.val r
  rw [predicate_split_outside_mark selected r outside] at count
  exact count

end ReducibleFlow.Formal


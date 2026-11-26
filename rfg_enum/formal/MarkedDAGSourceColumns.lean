module
public import MarkedColumnWeightedCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

theorem exact_source_columns_mark_sink (graph : ExactDAGSourceLayerGraph A B) (r : B) :
    Sink graph.val (.inr r) ↔ Sink (exactDAGSourceColumnsLabels.forward graph).fst.val r := by
  have sink := source_layer_right_sink_iff
    (fun a b => graph.val (.inr a) (.inr b)) (fun a b => graph.val (.inl a) (.inr b)) r
  rw [source_layer_relation_roundtrip graph.val graph.property.2.1] at sink
  exact sink

abbrev ExactMarkedSourceLayerGraph (A : Type u) (B : Type w) (r : B) :=
  {graph : ExactDAGSourceLayerGraph A B // Sink graph.val (.inr r)}

abbrev ExactMarkedSourceColumns (A : Type u) (B : Type w) (r : B) :=
  Sigma (fun core : MarkedSinkDAG B r => RequiredColumns A B (Source core.val.val))

noncomputable def exactMarkedSourceLayerEncode (r : B) (graph : ExactMarkedSourceLayerGraph A B r) :
    ExactMarkedSourceColumns A B r :=
  ⟨⟨(exactDAGSourceColumnsLabels.forward graph.val).fst,
    (exact_source_columns_mark_sink graph.val r).mp graph.property⟩,
    (exactDAGSourceColumnsLabels.forward graph.val).snd⟩

def exactMarkedSourceLayerDecode (r : B) (data : ExactMarkedSourceColumns A B r) :
    ExactMarkedSourceLayerGraph A B r :=
  ⟨exactDAGSourceLayerDecode (exactSourceColumnsToData ⟨data.fst.val, data.snd⟩),
    (source_layer_right_sink_iff data.fst.val.val data.snd.val r).mpr data.fst.property⟩

theorem exact_marked_source_layer_decode_encode (r : B) (graph : ExactMarkedSourceLayerGraph A B r) :
    exactMarkedSourceLayerDecode r (exactMarkedSourceLayerEncode r graph) = graph :=
  Subtype.ext (Subtype.ext (source_layer_relation_roundtrip graph.val.val graph.val.property.2.1))

theorem exact_marked_source_layer_encode_decode (r : B) (data : ExactMarkedSourceColumns A B r) :
    exactMarkedSourceLayerEncode r (exactMarkedSourceLayerDecode r data) = data := by
  rcases data with ⟨⟨core, sink⟩, edges, covered⟩
  rfl

noncomputable def exactMarkedSourceColumnsLabels (r : B) :
    LabelIso (ExactMarkedSourceLayerGraph A B r) (ExactMarkedSourceColumns A B r) where
  forward := exactMarkedSourceLayerEncode r
  backward := exactMarkedSourceLayerDecode r
  left_inverse := exact_marked_source_layer_decode_encode r
  right_inverse := exact_marked_source_layer_encode_decode r

noncomputable def exactMarkedSourceLayerListing (first : FiniteListing A) (second : FiniteListing B) (r : B) :
    FiniteListing (ExactMarkedSourceLayerGraph A B r) :=
  subtypeListing (exactDAGSourceLayerGraphListing first second) _

noncomputable def exactMarkedSourceColumnsListing (first : FiniteListing A) (second : FiniteListing B) (r : B) :
    FiniteListing (ExactMarkedSourceColumns A B r) :=
  sigmaListing (markedSinkDAGListing second r) (fun core => requiredColumnsListing first second (Source core.val.val))

theorem exact_marked_source_columns_integer_sum (first : FiniteListing A) (second : FiniteListing B) (r : B)
    (weight : ExactMarkedSourceColumns A B r → Int) :
    ((exactMarkedSourceLayerListing first second r).elements.map (fun graph =>
      weight (exactMarkedSourceColumnsLabels r |>.forward graph))).sum =
      ((exactMarkedSourceColumnsListing first second r).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (exactMarkedSourceColumnsLabels r) _ weight (fun _ => rfl)

theorem exact_marked_source_columns_indegree (first : FiniteListing A) (second : FiniteListing B) (r : B)
    (graph : ExactMarkedSourceLayerGraph A B r) :
    graphInDegree (sumListing first second) graph.val.val (.inr r) =
      selectionSize first.elements (fun a => (exactMarkedSourceLayerEncode r graph).snd.val a r) +
        graphInDegree second (exactMarkedSourceLayerEncode r graph).fst.val.val r := by
  have count := source_layer_mark_indegree first second
    (fun a b => graph.val.val (.inr a) (.inr b)) (fun a b => graph.val.val (.inl a) (.inr b)) r
  rw [source_layer_relation_roundtrip graph.val.val graph.val.property.2.1] at count
  exact count

theorem exact_marked_source_columns_monopoly (first : FiniteListing A) (second : FiniteListing B) (r : B)
    (graph : ExactMarkedSourceLayerGraph A B r) :
    graphMonopolyCount (sumListing first second) graph.val.val (.inr r) =
      selectionSize first.elements (fun a => (exactMarkedSourceLayerEncode r graph).snd.val a r ∧
        ∀ b, (exactMarkedSourceLayerEncode r graph).snd.val a b → b = r) +
          graphMonopolyCount second (exactMarkedSourceLayerEncode r graph).fst.val.val r := by
  have count := source_layer_mark_monopoly_count first second
    (fun a b => graph.val.val (.inr a) (.inr b)) (fun a b => graph.val.val (.inl a) (.inr b)) r
  rw [source_layer_relation_roundtrip graph.val.val graph.val.property.2.1] at count
  exact count

end ReducibleFlow.Formal


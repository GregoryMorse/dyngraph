module
public import RefinedDAGWeightedCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev SourceSupportedDAG (V : Type u) (selected : V → Prop) :=
  {graph : DAGraph V // Source graph.val = selected}

noncomputable def sourceSupportedDAGListing (vertices : FiniteListing V) (selected : V → Prop) :
    FiniteListing (SourceSupportedDAG V selected) := subtypeListing (dagraphListing vertices) _

abbrev DAGSourceSupports (V : Type u) := Sigma (fun selected : V → Prop => SourceSupportedDAG V selected)

def dagSourceSupportEncode (graph : DAGraph V) : DAGSourceSupports V := ⟨Source graph.val, graph, rfl⟩

def dagSourceSupportDecode (data : DAGSourceSupports V) : DAGraph V := data.snd.val

theorem dag_source_support_decode_encode (graph : DAGraph V) :
    dagSourceSupportDecode (dagSourceSupportEncode graph) = graph := rfl

theorem dag_source_support_encode_decode (data : DAGSourceSupports V) :
    dagSourceSupportEncode (dagSourceSupportDecode data) = data := by
  rcases data with ⟨selected, graph, same⟩
  cases same
  rfl

def dagSourceSupportLabels (V : Type u) : LabelIso (DAGraph V) (DAGSourceSupports V) where
  forward := dagSourceSupportEncode
  backward := dagSourceSupportDecode
  left_inverse := dag_source_support_decode_encode
  right_inverse := dag_source_support_encode_decode

noncomputable def dagSourceSupportsListing (vertices : FiniteListing V) : FiniteListing (DAGSourceSupports V) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (sourceSupportedDAGListing vertices)

theorem transported_dag_source_at {W : Type u} (labels : LabelIso V W) (graph : DAGraph V) (w : W) :
    Source (transportDAG labels graph).val w ↔ Source graph.val (labels.backward w) := by
  have flags := iso_source_iff (transportedRelationIso labels graph.val) (labels.backward w)
  change Source graph.val (labels.backward w) ↔
    Source (transportedRelation labels graph.val) (labels.forward (labels.backward w)) at flags
  rw [labels.right_inverse] at flags
  exact flags.symm

noncomputable def sourceSupportToExactLayer (selected : V → Prop) (graph : SourceSupportedDAG V selected) :
    ExactDAGSourceLayerGraph {v // selected v} {v // ¬ selected v} :=
  ⟨(transportDAG (predicateLabelIso selected) graph.val).val,
    (transportDAG (predicateLabelIso selected) graph.val).property, by
      intro a
      apply (transported_dag_source_at (predicateLabelIso selected) graph.val (.inl a)).mpr
      change Source graph.val a.val
      rw [graph.property]
      exact a.property, by
      intro b source
      have old := (transported_dag_source_at (predicateLabelIso selected) graph.val (.inr b)).mp source
      change Source graph.val b.val at old
      rw [graph.property] at old
      exact b.property old⟩

noncomputable def exactLayerToSourceSupport (selected : V → Prop)
    (graph : ExactDAGSourceLayerGraph {v // selected v} {v // ¬ selected v}) : SourceSupportedDAG V selected :=
  ⟨transportDAG (predicateLabelIso selected).symm ⟨graph.val, graph.property.1⟩, by
    funext v
    apply propext
    have source := transported_dag_source_at (predicateLabelIso selected).symm
      ⟨graph.val, graph.property.1⟩ v
    refine source.trans ?_
    change Source graph.val (predicateSplit selected v) ↔ selected v
    unfold predicateSplit
    by_cases mark : selected v
    · rw [dif_pos mark]
      exact ⟨fun _ => mark, fun _ => graph.property.2.1 ⟨v, mark⟩⟩
    · rw [dif_neg mark]
      exact ⟨fun hit => False.elim (graph.property.2.2 ⟨v, mark⟩ hit), fun hit => False.elim (mark hit)⟩⟩

theorem source_support_exact_layer_source_support (selected : V → Prop) (graph : SourceSupportedDAG V selected) :
    exactLayerToSourceSupport selected (sourceSupportToExactLayer selected graph) = graph := by
  apply Subtype.ext
  exact transported_dag_roundtrip (predicateLabelIso selected) graph.val

theorem exact_layer_source_support_exact_layer (selected : V → Prop)
    (graph : ExactDAGSourceLayerGraph {v // selected v} {v // ¬ selected v}) :
    sourceSupportToExactLayer selected (exactLayerToSourceSupport selected graph) = graph :=
  Subtype.ext (transported_relation_roundtrip (predicateLabelIso selected).symm graph.val)

noncomputable def sourceSupportExactLayerLabels (selected : V → Prop) :
    LabelIso (SourceSupportedDAG V selected) (ExactDAGSourceLayerGraph {v // selected v} {v // ¬ selected v}) where
  forward := sourceSupportToExactLayer selected
  backward := exactLayerToSourceSupport selected
  left_inverse := source_support_exact_layer_source_support selected
  right_inverse := exact_layer_source_support_exact_layer selected

theorem dag_source_support_weighted_sum (vertices : FiniteListing V) (value : Nat → Nat → Int) :
    ((acyclicGraphListing vertices).elements.map (fun graph =>
      value (selectionSize vertices.elements (Source graph.val)) (selectionSize vertices.elements (Sink graph.val)))).sum =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        ((exactDAGSourceLayerGraphListing (subtypeListing vertices selected)
          (subtypeListing vertices (fun v => ¬ selected v))).elements.map (fun graph =>
            value (selectionSize vertices.elements selected)
              (selectionSize (sumListing (subtypeListing vertices selected)
                (subtypeListing vertices (fun v => ¬ selected v))).elements (Sink graph.val)))).sum)).sum := by
  have tagged := weighted_sum_relabel_integer (acyclicGraphListing vertices) (dagSourceSupportsListing vertices)
    (dagSourceSupportLabels V)
    (fun graph => value (selectionSize vertices.elements (Source graph.val)) (selectionSize vertices.elements (Sink graph.val)))
    (fun data => value (selectionSize vertices.elements data.fst) (selectionSize vertices.elements (Sink data.snd.val.val)))
    (fun _ => rfl)
  refine tagged.trans ?_
  unfold dagSourceSupportsListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  apply weighted_sum_relabel_integer _ _ (sourceSupportExactLayerLabels selected)
  intro graph
  apply congrArg (value (selectionSize vertices.elements selected))
  exact transported_dag_sink_count vertices
    (sumListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v)))
    (predicateLabelIso selected) graph.val

end ReducibleFlow.Formal


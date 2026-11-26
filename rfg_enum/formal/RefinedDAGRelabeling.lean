module
public import RefinedDAGSourceLayers
public import GraphRelabeling
public import SourceComponentRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem iso_sink_iff {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (v : V) :
    Sink E v ↔ Sink F (iso.forward v) := by
  constructor
  · intro sink a edge
    have old := (iso.symm.edge_iff (iso.forward v) a).mp edge
    change E (iso.backward (iso.forward v)) (iso.backward a) at old
    rw [iso.left_inverse] at old
    exact sink _ old
  · intro sink a edge
    exact sink _ ((iso.edge_iff v a).mp edge)

def transportDAG (labels : LabelIso V W) (graph : DAGraph V) : DAGraph W :=
  ⟨transportedRelation labels graph.val, graph_iso_acyclic (transportedRelationIso labels graph.val) graph.property⟩

theorem transported_dag_roundtrip (labels : LabelIso V W) (graph : DAGraph V) :
    transportDAG labels.symm (transportDAG labels graph) = graph :=
  Subtype.ext (transported_relation_roundtrip labels graph.val)

theorem transported_dag_source_count (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (graph : DAGraph V) :
    selectionSize source.elements (Source graph.val) =
      selectionSize target.elements (Source (transportDAG labels graph).val) :=
  selection_size_marked_relabel source target labels _ _
    (fun v => (iso_source_iff (transportedRelationIso labels graph.val) v).symm)

theorem transported_dag_sink_count (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (graph : DAGraph V) :
    selectionSize source.elements (Sink graph.val) =
      selectionSize target.elements (Sink (transportDAG labels graph).val) :=
  selection_size_marked_relabel source target labels _ _
    (fun v => (iso_sink_iff (transportedRelationIso labels graph.val) v).symm)

def transportRefinedDAG (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (k l : Nat)
    (graph : {graph : DAGraph V // selectionSize source.elements (Source graph.val) = k ∧
      selectionSize source.elements (Sink graph.val) = l}) :
    {graph : DAGraph W // selectionSize target.elements (Source graph.val) = k ∧
      selectionSize target.elements (Sink graph.val) = l} :=
  ⟨transportDAG labels graph.val,
    (transported_dag_source_count source target labels graph.val).symm.trans graph.property.1,
    (transported_dag_sink_count source target labels graph.val).symm.trans graph.property.2⟩

theorem dag_source_sink_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (k l : Nat) :
    DAGSourceSinkCount source k l = DAGSourceSinkCount target k l := by
  apply cardinality_bijection _ _ (transportRefinedDAG source target labels k l)
    (transportRefinedDAG target source labels.symm k l)
  · intro graph
    exact Subtype.ext (transported_dag_roundtrip labels graph.val)
  · intro graph
    exact Subtype.ext (transported_dag_roundtrip labels.symm graph.val)

theorem dag_source_sink_count_by_size (vertices : FiniteListing V) (k l : Nat) :
    DAGSourceSinkCount vertices k l = DAGSourceSinkNumber vertices.elements.length k l :=
  dag_source_sink_count_relabel vertices (finListing vertices.elements.length) (listingLabelIso vertices) k l

end ReducibleFlow.Formal


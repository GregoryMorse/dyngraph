module
public import MarkedDAGStatistics
public import EquivariantSourceSinkRelabeling
public import TerminalFlatCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

theorem iso_only_output_neighbor {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (r a : V) :
    OnlyOutputNeighbor E r a ↔ OnlyOutputNeighbor F (iso.forward r) (iso.forward a) := by
  constructor
  · rintro ⟨hit, only⟩
    refine ⟨(iso.edge_iff a r).mp hit, ?_⟩
    intro b edge
    have old := (iso.symm.edge_iff (iso.forward a) b).mp edge
    change E (iso.backward (iso.forward a)) (iso.backward b) at old
    rw [iso.left_inverse] at old
    have same := congrArg iso.forward (only (iso.backward b) old)
    rw [iso.right_inverse] at same
    exact same
  · rintro ⟨hit, only⟩
    refine ⟨(iso.edge_iff a r).mpr hit, ?_⟩
    intro b edge
    have same := congrArg iso.backward (only (iso.forward b) ((iso.edge_iff a b).mp edge))
    rw [iso.left_inverse, iso.left_inverse] at same
    exact same

theorem transported_dag_mark_indegree (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (graph : DAGraph V) (r : V) :
    graphInDegree source graph.val r = graphInDegree target (transportDAG labels graph).val (labels.forward r) :=
  selection_size_marked_relabel source target labels _ _
    (fun a => ((transportedRelationIso labels graph.val).edge_iff a r).symm)

theorem transported_dag_mark_monopoly_count (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (graph : DAGraph V) (r : V) :
    graphMonopolyCount source graph.val r =
      graphMonopolyCount target (transportDAG labels graph).val (labels.forward r) :=
  selection_size_marked_relabel source target labels _ _
    (fun a => (iso_only_output_neighbor (transportedRelationIso labels graph.val) r a).symm)

def transportMarkedSinkDAG (labels : LabelIso V W) (r : V) (s : W) (marks : labels.forward r = s)
    (graph : MarkedSinkDAG V r) : MarkedSinkDAG W s :=
  ⟨transportDAG labels graph.val, by
    have sink := (iso_sink_iff (transportedRelationIso labels graph.val.val) r).mp graph.property
    change Sink (transportDAG labels graph.val).val (labels.forward r) at sink
    rw [marks] at sink
    exact sink⟩

abbrev MarkedDAGStratum (vertices : FiniteListing V) (r : V) (k l d o : Nat) :=
  {graph : MarkedSinkDAG V r // selectionSize vertices.elements (Source graph.val.val) = k ∧
    selectionSize vertices.elements (Sink graph.val.val) = l ∧ graphInDegree vertices graph.val.val r = d ∧
      graphMonopolyCount vertices graph.val.val r = o}

def transportMarkedDAGStratum (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (r : V) (s : W) (marks : labels.forward r = s) (k l d o : Nat)
    (graph : MarkedDAGStratum source r k l d o) : MarkedDAGStratum target s k l d o :=
  ⟨transportMarkedSinkDAG labels r s marks graph.val,
    (transported_dag_source_count source target labels graph.val.val).symm.trans graph.property.1,
    (transported_dag_sink_count source target labels graph.val.val).symm.trans graph.property.2.1,
    (by
      change graphInDegree target (transportDAG labels graph.val.val).val s = d
      rw [← marks]
      exact (transported_dag_mark_indegree source target labels graph.val.val r).symm.trans graph.property.2.2.1),
    (by
      change graphMonopolyCount target (transportDAG labels graph.val.val).val s = o
      rw [← marks]
      exact (transported_dag_mark_monopoly_count source target labels graph.val.val r).symm.trans graph.property.2.2.2)⟩

theorem marked_dag_source_sink_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (r : V) (s : W) (marks : labels.forward r = s) (k l d o : Nat) :
    MarkedDAGSourceSinkCount source r k l d o = MarkedDAGSourceSinkCount target s k l d o := by
  have reverseMark : labels.symm.forward s = r := by
    change labels.backward s = r
    rw [← marks, labels.left_inverse]
  apply cardinality_bijection _ _ (transportMarkedDAGStratum source target labels r s marks k l d o)
    (transportMarkedDAGStratum target source labels.symm s r reverseMark k l d o)
  · intro graph
    exact Subtype.ext (Subtype.ext (transported_dag_roundtrip labels graph.val.val))
  · intro graph
    exact Subtype.ext (Subtype.ext (transported_dag_roundtrip labels.symm graph.val.val))

theorem marked_dag_source_sink_count_by_size (vertices : FiniteListing V) (r : V) (k l d o : Nat) :
    MarkedDAGSourceSinkCount vertices r k l d o = MarkedDAGSourceSinkNumber vertices.elements.length k l d o := by
  let complement := subtypeListing vertices (fun v => v ≠ r)
  let labels := (sinkOptionLabels r).trans (protectedOptionLabels (listingLabelIso complement))
  have mark : labels.forward r = none := by
    change (protectedOptionLabels (listingLabelIso complement)).forward ((sinkOptionLabels r).forward r) = none
    rw [sink_option_labels_sink]
    rfl
  have result := marked_dag_source_sink_count_relabel vertices
    (optionListing (finListing complement.elements.length)) labels r none mark k l d o
  have complementSize : complement.elements.length = vertices.elements.length - 1 := split_root_complement_size vertices r
  rw [complementSize] at result
  have positive : 0 < vertices.elements.length := by
    have length := bijection_listing_length vertices (optionListing complement)
      (sinkOptionLabels r).forward (sinkOptionLabels r).backward
      (sinkOptionLabels r).left_inverse (sinkOptionLabels r).right_inverse
    rw [option_listing_size] at length
    omega
  have size : vertices.elements.length = (vertices.elements.length - 1) + 1 := by omega
  rw [size, MarkedDAGSourceSinkNumber]
  exact result

end ReducibleFlow.Formal


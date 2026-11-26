module
public import ElectionStrongKernels
public import ElectionRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def ElectionGraph (mode : ElectionMode) (V : Type u) :=
  {E : V → V → Prop // Loopless E ∧ ElectionModeValid mode E}

noncomputable def electionGraphListing (vertices : FiniteListing V) (mode : ElectionMode) :
    FiniteListing (ElectionGraph mode V) := subtypeListing (relationListing vertices.elements vertices.complete) _

noncomputable def ElectionGraphNumber (mode : ElectionMode) (n : Nat) : Nat :=
  finiteCardinality ⟨electionGraphListing (finListing n) mode⟩

def SourceElectionModeValid (mode : ElectionMode) (E : V → V → Prop) (C : SourceComponent E) : Prop :=
  match mode with
  | .some => ∃ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h
  | .every => ∀ h : {v : V // componentOf E v = C.val}, T1T2Collapse (componentRelation E C.val) h

theorem election_mode_component_iff (vertices : FiniteListing V) (mode : ElectionMode) (E : V → V → Prop) :
    ElectionModeValid mode E ↔ NonSourceElectionRegions E ∧ ∀ C, SourceElectionModeValid mode E C := by
  cases mode with
  | some => exact some_election_component_iff vertices E
  | every => exact every_election_component_iff vertices E

theorem graph_iso_election_mode_iff (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) :
    ElectionModeValid mode E ↔ ElectionModeValid mode F := by
  cases mode with
  | some => exact graph_iso_some_election_iff source target iso
  | every => exact graph_iso_every_election_iff source target iso

def transportElectionGraph (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (labels : LabelIso V W) (graph : ElectionGraph mode V) : ElectionGraph mode W :=
  ⟨transportedRelation labels graph.val, fun v => graph.property.1 (labels.backward v),
    (graph_iso_election_mode_iff source target mode (transportedRelationIso labels graph.val)).mp graph.property.2⟩

theorem election_graph_transport_roundtrip (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (labels : LabelIso V W) (graph : ElectionGraph mode V) :
    transportElectionGraph target source mode labels.symm (transportElectionGraph source target mode labels graph) = graph :=
  Subtype.ext (transported_relation_roundtrip labels graph.val)

theorem election_graph_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (labels : LabelIso V W) :
    finiteCardinality ⟨electionGraphListing source mode⟩ = finiteCardinality ⟨electionGraphListing target mode⟩ :=
  cardinality_bijection _ _ (transportElectionGraph source target mode labels)
    (transportElectionGraph target source mode labels.symm)
    (election_graph_transport_roundtrip source target mode labels)
    (election_graph_transport_roundtrip target source mode labels.symm)

theorem election_graph_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (mode : ElectionMode) (same : source.elements.length = target.elements.length) :
    finiteCardinality ⟨electionGraphListing source mode⟩ = finiteCardinality ⟨electionGraphListing target mode⟩ :=
  election_graph_count_relabel source target mode (equalSizeLabelIso source target same)

theorem election_graph_count_by_size (vertices : FiniteListing V) (mode : ElectionMode) :
    finiteCardinality ⟨electionGraphListing vertices mode⟩ = ElectionGraphNumber mode vertices.elements.length :=
  election_graph_count_equal_size vertices (finListing vertices.elements.length) mode (fin_listing_length _).symm

end ReducibleFlow.Formal


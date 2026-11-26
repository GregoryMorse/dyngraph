module
public import OuterForestSieve
public import GraphRelabeling

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def isoDirectedEdge {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    (edge : DirectedEdge E) : DirectedEdge F :=
  ⟨(iso.forward edge.val.1, iso.forward edge.val.2), (iso.edge_iff _ _).mp edge.property⟩

def graphIsoEdgeLabels {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) :
    LabelIso (DirectedEdge E) (DirectedEdge F) where
  forward := isoDirectedEdge iso
  backward := isoDirectedEdge iso.symm
  left_inverse := fun edge => Subtype.ext (Prod.ext (iso.left_inverse edge.val.1) (iso.left_inverse edge.val.2))
  right_inverse := fun edge => Subtype.ext (Prod.ext (iso.right_inverse edge.val.1) (iso.right_inverse edge.val.2))

theorem graph_mass_relabel (source : FiniteListing V) (target : FiniteListing W)
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F)
    (first : V → Nat) (second : W → Nat) (weights : ∀ v, first v = second (iso.forward v)) :
    graphMassWeight source first E = graphMassWeight target second F := by
  rw [graph_mass_weight_edges, graph_mass_weight_edges]
  exact weighted_product_relabel (edgeListing source E) (edgeListing target F) (graphIsoEdgeLabels iso)
    (fun edge => first edge.val.1) (fun edge => second edge.val.1) (fun edge => weights edge.val.1)

noncomputable def transportSomewhereGraph (iso : LabelIso V W) (target : FiniteListing W)
    (graph : SomewhereStrongGraph V) : SomewhereStrongGraph W := by
  let E := transportedRelation iso graph.val.val
  let graphIso := transportedRelationIso iso graph.val.val
  have strong : Strong E := graph_iso_strong graphIso graph.val.property.1
  have loopless : Loopless E := fun v edge => graph.val.property.2 (iso.backward v) edge
  have header : HasUnpointedHeader E := by
    obtain ⟨h, valid⟩ := graph.property
    have hu := iso_hu graphIso (collapse_hu valid)
    have collapse := (finite_collapse_iff_hu target.elements target.complete (strong (iso.forward h))).mpr hu
    exact ⟨iso.forward h, collapse⟩
  exact ⟨⟨E, strong, loopless⟩, header⟩

theorem somewhere_graph_transport_roundtrip (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (graph : SomewhereStrongGraph V) :
    transportSomewhereGraph iso.symm source (transportSomewhereGraph iso target graph) = graph :=
  Subtype.ext (Subtype.ext (transported_relation_roundtrip iso graph.val.val))

noncomputable def somewhereGraphLabels (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) : LabelIso (SomewhereStrongGraph V) (SomewhereStrongGraph W) :=
  ⟨transportSomewhereGraph iso target, transportSomewhereGraph iso.symm source,
    somewhere_graph_transport_roundtrip source target iso,
    somewhere_graph_transport_roundtrip target source iso.symm⟩

/-- The actual existential graph mass depends on the labeled capacity
multiset, not on the arbitrary names or listing order of the vertices. -/
theorem unpointed_header_mass_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) :
    unpointedHeaderMass source first = unpointedHeaderMass target second := by
  apply weighted_sum_relabel (somewhereStrongGraphListing source) (somewhereStrongGraphListing target)
    (somewhereGraphLabels source target iso)
  intro graph
  exact graph_mass_relabel source target (transportedRelationIso iso graph.val.val) first second weights

theorem integer_mass_state_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (masses : ∀ v, first v = second (iso.forward v)) :
    unpointedHeaderMass source (fun v => 2 ^ first v - 1) =
      unpointedHeaderMass target (fun v => 2 ^ second v - 1) :=
  unpointed_header_mass_relabel source target iso _ _ (fun v => congrArg (fun n => 2 ^ n - 1) (masses v))

end ReducibleFlow.Formal


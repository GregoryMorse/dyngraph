module
public import DegreeSourceSinkSignedCounts
public import FixedUnitCycleRemoval
public import StrongSetSignedProductBijection

@[expose] public section

/-! A structural endpoint in an SCC-discrete graph is a mandatory
isolated loopless singleton. BOTH full removal/insertion maps retain the
entire invariant discrete graph on the physical root complement. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem degree_discrete_source_is_sink {E : V → V → Prop} {root : V}
    (discrete : SccDiscrete E) (source : Source E root) : Sink E root := by
  intro v edge
  have same := source_reachable_start_equal source (discrete root v edge).2
  subst v
  exact source root edge

theorem degree_discrete_sink_is_source {E : V → V → Prop} {root : V}
    (discrete : SccDiscrete E) (sink : Sink E root) : Source E root := by
  intro v edge
  have same := reach_from_sink_eq sink (discrete v root edge).2
  subst v
  exact sink root edge

theorem degree_discrete_endpoint_scc_singleton {E : V → V → Prop} {root v : V}
    (source : Source E root) : SameSCC E root v ↔ v = root := by
  constructor
  · intro same
    exact source_reachable_start_equal source same.2
  · intro same
    subst v
    exact ⟨Reach.refl, Reach.refl⟩

abbrev DegreeDiscreteEndpointGraph (permutation : LabelIso V V) (loops : Bool) (root : V) :=
  {graph : StrongSetFixedGraph permutation loops // Source graph.val.val root}

def degreeDiscreteEndpointRemove {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root) (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    StrongSetFixedGraph (fixedRootComplementPermutation permutation root fixed) loops := by
  have sink := degree_discrete_source_is_sink graph.val.val.property.2 graph.property
  have noEntry : ∀ a b, ¬ (a ≠ root) → b ≠ root → ¬ graph.val.val.val a b := by
    intro a b first _ edge
    have same : a = root := Classical.byContradiction first
    subst a
    exact sink b edge
  refine ⟨⟨inducedRelation graph.val.val.val (fun v => v ≠ root),
    ((scc_source_loop_family_cut_iff loops graph.val.val.val (fun v => v ≠ root)).mp graph.val.val.property.1).1,
    ?_⟩, sccSourceInducedInvariant graph.val.property (fixedRootComplementPredicate permutation root fixed)⟩
  intro a b edge
  exact (scc_source_cut_induced_scc_iff noEntry a b).mpr (graph.val.val.property.2 a.val b.val edge)

def degreeDiscreteEndpointEdges {root : V} (E : RootComplement root → RootComplement root → Prop) :
    V → V → Prop := fun a b => ∃ (first : a ≠ root) (last : b ≠ root), E ⟨a, first⟩ ⟨b, last⟩

theorem degree_discrete_endpoint_insert_getter {root : V}
    (E : RootComplement root → RootComplement root → Prop) (a b : RootComplement root) :
    degreeDiscreteEndpointEdges E a.val b.val ↔ E a b :=
  ⟨fun ⟨_, _, edge⟩ => edge, fun edge => ⟨a.property, b.property, edge⟩⟩

def degreeDiscreteEndpointInsert {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root)
    (graph : StrongSetFixedGraph (fixedRootComplementPermutation permutation root fixed) loops) :
    DegreeDiscreteEndpointGraph permutation loops root := by
  have complementInvariant := (fixedRootComplementPredicate permutation root fixed).property
  refine ⟨⟨⟨degreeDiscreteEndpointEdges graph.val.val, ?_, ?_⟩, ?_⟩, ?_⟩
  · cases loops with
    | true => trivial
    | false =>
      intro v edge
      obtain ⟨first, _, arc⟩ := edge
      exact graph.val.property.1 ⟨v, first⟩ arc
  · intro a b edge
    obtain ⟨first, last, arc⟩ := edge
    have same := graph.val.property.2 ⟨a, first⟩ ⟨b, last⟩ arc
    exact ⟨reach_map Subtype.val (fun x y e => ⟨x.property, y.property, e⟩) same.1,
      reach_map Subtype.val (fun x y e => ⟨x.property, y.property, e⟩) same.2⟩
  · intro a b
    constructor
    · intro ⟨first, last, arc⟩
      exact ⟨(complementInvariant a).mp first, (complementInvariant b).mp last,
        (graph.property ⟨a, first⟩ ⟨b, last⟩).mp arc⟩
    · intro ⟨first, last, arc⟩
      have beforeA := (complementInvariant a).mpr first
      have beforeB := (complementInvariant b).mpr last
      exact ⟨beforeA, beforeB, (graph.property ⟨a, beforeA⟩ ⟨b, beforeB⟩).mpr arc⟩
  · intro v edge
    exact edge.elim (fun _ tail => tail.elim (fun last _ => last rfl))

theorem degree_discrete_endpoint_insert_remove {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root) (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    degreeDiscreteEndpointInsert fixed (degreeDiscreteEndpointRemove fixed graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · intro ⟨_, _, edge⟩
    exact edge
  · intro edge
    have first : a ≠ root := by
      intro same
      subst a
      exact degree_discrete_source_is_sink graph.val.val.property.2 graph.property b edge
    have last : b ≠ root := by
      intro same
      subst b
      exact graph.property a edge
    exact ⟨first, last, edge⟩

theorem degree_discrete_endpoint_remove_insert {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root)
    (graph : StrongSetFixedGraph (fixedRootComplementPermutation permutation root fixed) loops) :
    degreeDiscreteEndpointRemove fixed (degreeDiscreteEndpointInsert fixed graph) = graph := by
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  exact propext (degree_discrete_endpoint_insert_getter graph.val.val a b)

def degreeDiscreteEndpointLabels (permutation : LabelIso V V) (loops : Bool) (root : V)
    (fixed : permutation.forward root = root) :
    LabelIso (DegreeDiscreteEndpointGraph permutation loops root)
      (StrongSetFixedGraph (fixedRootComplementPermutation permutation root fixed) loops) where
  forward := degreeDiscreteEndpointRemove fixed
  backward := degreeDiscreteEndpointInsert fixed
  left_inverse := degree_discrete_endpoint_insert_remove fixed
  right_inverse := degree_discrete_endpoint_remove_insert fixed

noncomputable def degreeDiscreteEndpointGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) :
    FiniteListing (DegreeDiscreteEndpointGraph permutation loops root) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation) _

theorem degree_discrete_endpoint_whole_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    finiteCardinality ⟨degreeDiscreteEndpointGraphListing vertices permutation loops root⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => v ≠ root))
        (sccSourceDiscreteFamily loops) (fixedRootComplementPermutation permutation root fixed)⟩ :=
  cardinality_bijection _ _ (degreeDiscreteEndpointLabels permutation loops root fixed).forward
    (degreeDiscreteEndpointLabels permutation loops root fixed).backward
    (degreeDiscreteEndpointLabels permutation loops root fixed).left_inverse
    (degreeDiscreteEndpointLabels permutation loops root fixed).right_inverse

end ReducibleFlow.Formal


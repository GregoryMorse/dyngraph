module
public import DegreeEndpointFrameGuards

@[expose] public section

/-! Removing a mandatory isolated endpoint preserves every other
physical degree guard. BOTH maps remove TWO distinct ordered loopless
endpoint atoms from the positive isolated Strong SET factor. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem degree_discrete_endpoint_remove_other_source_iff {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root) (graph : DegreeDiscreteEndpointGraph permutation loops root)
    (other : RootComplement root) :
    Source graph.val.val.val other.val ↔ Source (degreeDiscreteEndpointRemove fixed graph).val.val other := by
  classical
  constructor
  · intro source v
    exact source v.val
  · intro source v edge
    by_cases different : v ≠ root
    · exact source ⟨v, different⟩ edge
    · have same : v = root := Classical.byContradiction different
      subst v
      exact degree_discrete_source_is_sink graph.val.val.property.2 graph.property other.val edge

theorem degree_discrete_endpoint_remove_other_sink_iff {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root) (graph : DegreeDiscreteEndpointGraph permutation loops root)
    (other : RootComplement root) :
    Sink graph.val.val.val other.val ↔ Sink (degreeDiscreteEndpointRemove fixed graph).val.val other := by
  classical
  constructor
  · intro sink v
    exact sink v.val
  · intro sink v edge
    by_cases different : v ≠ root
    · exact sink ⟨v, different⟩ edge
    · have same : v = root := Classical.byContradiction different
      subst v
      exact graph.property other.val edge

abbrev DegreeDiscreteTwoEndpointGraph (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :=
  {graph : StrongSetFixedGraph permutation loops // Source graph.val.val entry ∧ Sink graph.val.val exit}

def degreeDiscreteTwoEndpointRemove {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (entryFixed : permutation.forward entry = entry) (different : exit ≠ entry)
    (graph : DegreeDiscreteTwoEndpointGraph permutation loops entry exit) :
    DegreeDiscreteSinkGraph (fixedRootComplementPermutation permutation entry entryFixed) loops ⟨exit, different⟩ :=
  ⟨degreeDiscreteEndpointRemove entryFixed ⟨graph.val, graph.property.1⟩,
    (degree_discrete_endpoint_remove_other_sink_iff entryFixed ⟨graph.val, graph.property.1⟩ ⟨exit, different⟩).mp graph.property.2⟩

def degreeDiscreteTwoEndpointInsert {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (entryFixed : permutation.forward entry = entry) (different : exit ≠ entry)
    (graph : DegreeDiscreteSinkGraph (fixedRootComplementPermutation permutation entry entryFixed) loops ⟨exit, different⟩) :
    DegreeDiscreteTwoEndpointGraph permutation loops entry exit := by
  let joined := degreeDiscreteEndpointInsert entryFixed graph.val
  refine ⟨joined.val, joined.property, ?_⟩
  have sink := graph.property
  have inverse := degree_discrete_endpoint_remove_insert entryFixed graph.val
  rw [← inverse] at sink
  exact (degree_discrete_endpoint_remove_other_sink_iff entryFixed joined ⟨exit, different⟩).mpr sink

theorem degree_discrete_two_endpoint_insert_remove {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (entryFixed : permutation.forward entry = entry) (different : exit ≠ entry)
    (graph : DegreeDiscreteTwoEndpointGraph permutation loops entry exit) :
    degreeDiscreteTwoEndpointInsert entryFixed different (degreeDiscreteTwoEndpointRemove entryFixed different graph) = graph :=
  Subtype.ext (congrArg (fun value : DegreeDiscreteEndpointGraph permutation loops entry => value.val)
    (degree_discrete_endpoint_insert_remove entryFixed ⟨graph.val, graph.property.1⟩))

theorem degree_discrete_two_endpoint_remove_insert {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (entryFixed : permutation.forward entry = entry) (different : exit ≠ entry)
    (graph : DegreeDiscreteSinkGraph (fixedRootComplementPermutation permutation entry entryFixed) loops ⟨exit, different⟩) :
    degreeDiscreteTwoEndpointRemove entryFixed different (degreeDiscreteTwoEndpointInsert entryFixed different graph) = graph :=
  Subtype.ext (degree_discrete_endpoint_remove_insert entryFixed graph.val)

def degreeDiscreteTwoEndpointFirstLabels (permutation : LabelIso V V) (loops : Bool) (entry exit : V)
    (entryFixed : permutation.forward entry = entry) (different : exit ≠ entry) :
    LabelIso (DegreeDiscreteTwoEndpointGraph permutation loops entry exit)
      (DegreeDiscreteSinkGraph (fixedRootComplementPermutation permutation entry entryFixed) loops ⟨exit, different⟩) where
  forward := degreeDiscreteTwoEndpointRemove entryFixed different
  backward := degreeDiscreteTwoEndpointInsert entryFixed different
  left_inverse := degree_discrete_two_endpoint_insert_remove entryFixed different
  right_inverse := degree_discrete_two_endpoint_remove_insert entryFixed different

def degreeDiscreteTwoEndpointLabels (permutation : LabelIso V V) (loops : Bool) (entry exit : V)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) (different : exit ≠ entry) :
    LabelIso (DegreeDiscreteTwoEndpointGraph permutation loops entry exit)
      (StrongSetFixedGraph (fixedRootComplementPermutation
        (fixedRootComplementPermutation permutation entry entryFixed) ⟨exit, different⟩ (Subtype.ext exitFixed)) loops) :=
  (degreeDiscreteTwoEndpointFirstLabels permutation loops entry exit entryFixed different).trans
    (degreeDiscreteSinkLabels (fixedRootComplementPermutation permutation entry entryFixed) loops
      ⟨exit, different⟩ (Subtype.ext exitFixed))

noncomputable def degreeDiscreteTwoEndpointGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :
    FiniteListing (DegreeDiscreteTwoEndpointGraph permutation loops entry exit) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation) _

theorem degree_discrete_two_endpoint_whole_positive_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (entry exit : V)
    (entryFixed : permutation.forward entry = entry) (exitFixed : permutation.forward exit = exit) (different : exit ≠ entry) :
    finiteCardinality ⟨degreeDiscreteTwoEndpointGraphListing vertices permutation loops entry exit⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing
        (subtypeListing (subtypeListing vertices (fun v => v ≠ entry)) (fun v => v ≠ (⟨exit, different⟩ : RootComplement entry)))
        (sccSourceDiscreteFamily loops)
        (fixedRootComplementPermutation (fixedRootComplementPermutation permutation entry entryFixed)
          ⟨exit, different⟩ (Subtype.ext exitFixed))⟩ :=
  cardinality_bijection _ _ (degreeDiscreteTwoEndpointLabels permutation loops entry exit entryFixed exitFixed different).forward
    (degreeDiscreteTwoEndpointLabels permutation loops entry exit entryFixed exitFixed different).backward
    (degreeDiscreteTwoEndpointLabels permutation loops entry exit entryFixed exitFixed different).left_inverse
    (degreeDiscreteTwoEndpointLabels permutation loops entry exit entryFixed exitFixed different).right_inverse

end ReducibleFlow.Formal


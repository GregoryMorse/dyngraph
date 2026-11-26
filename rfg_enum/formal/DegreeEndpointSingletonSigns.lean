module
public import DegreeEndpointSingletonGraphs

@[expose] public section

/-! The mandatory loopless physical endpoint is one fixed SCC orbit.
Removing it preserves the marked sign and negates the unmarked sign,
for BOTH loop conventions and the entire original graph population. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def degreeDiscreteEndpointSingletonCut {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root) (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    SccSourceInvariantCut permutation graph.val.val.val := by
  refine ⟨fixedSingletonPredicate permutation root fixed, ?_, ?_⟩
  · intro a b edge
    change graph.val.val.val a.val b.val at edge
    have last : b.val = root := b.property
    rw [last] at edge
    exact False.elim (graph.property a.val edge)
  · intro a b _ inside edge
    subst b
    exact graph.property a edge

def degreeDiscreteEndpointComplementCut {permutation : LabelIso V V} {loops : Bool} {root : V}
    (fixed : permutation.forward root = root) (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    SccSourceInvariantCut permutation graph.val.val.val := by
  refine ⟨fixedRootComplementPredicate permutation root fixed,
    (degreeDiscreteEndpointRemove fixed graph).val.property.2, ?_⟩
  intro a b outside _ edge
  have same : a = root := Classical.byContradiction outside
  subst a
  exact degree_discrete_source_is_sink graph.val.val.property.2 graph.property b edge

theorem degree_discrete_endpoint_singleton_orbit_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root)
    (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v = root))
      (invariantSubsetPermutation permutation (fixedSingletonPredicate permutation root fixed))
      (inducedRelation graph.val.val.val (fun v => v = root))
      (sccSourceInducedInvariant graph.val.property (fixedSingletonPredicate permutation root fixed)) = 1 := by
  let selected := fixedSingletonPredicate permutation root fixed
  let labels := invariantSubsetPermutation permutation selected
  let E := inducedRelation graph.val.val.val selected.val
  let invariant := sccSourceInducedInvariant graph.val.property selected
  let atom : {v : V // v = root} := ⟨root, rfl⟩
  let only := sccSourceVertexOrbit labels E invariant atom
  have unique : ∀ orbit : SccSourceOrbit labels E invariant, orbit = only := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h component =>
      induction component using Quotient.inductionOn with
      | h v =>
        have same : v = atom := Subtype.ext v.property
        cases same
        rfl
  let listing : FiniteListing (SccSourceOrbit labels E invariant) :=
    ⟨[only], by simp, fun orbit => List.mem_singleton.mpr (unique orbit)⟩
  exact bijection_listing_length (sccSourceOrbitListing (subtypeListing vertices selected.val) labels E invariant)
    listing id id (fun _ => rfl) (fun _ => rfl)

theorem degree_discrete_endpoint_entire_orbit_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root)
    (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property =
      1 + sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed)
        (degreeDiscreteEndpointRemove fixed graph).val.val
        (degreeDiscreteEndpointRemove fixed graph).property := by
  classical
  let first := degreeDiscreteEndpointSingletonCut fixed graph
  let second := degreeDiscreteEndpointComplementCut fixed graph
  let orbits := sccSourceOrbitListing vertices permutation graph.val.val.val graph.val.property
  let one := (sccSourceCutToChoices graph.val.property first).val
  let two := (sccSourceCutToChoices graph.val.property second).val
  have disjoint : ∀ orbit, one orbit → ¬ two orbit := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h component =>
      induction component using Quotient.inductionOn with
      | h v => exact fun same different => different same
  have exhaustive : (fun orbit => one orbit ∨ two orbit) = fun _ => True := by
    funext orbit
    induction orbit using Quotient.inductionOn with
    | h component =>
      induction component using Quotient.inductionOn with
      | h v => exact propext ⟨fun _ => True.intro, fun _ => Classical.em (v = root)⟩
  have split := endpoint_disjoint_selection_union orbits.elements one two disjoint
  rw [exhaustive] at split
  have all : selectionSize orbits.elements (fun _ => True) = orbits.elements.length := by
    unfold selectionSize
    simp
  rw [all] at split
  change sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property = _ at split
  rw [scc_source_cut_internal_orbit_count vertices permutation graph.val.val.val graph.val.property first,
    scc_source_cut_internal_orbit_count vertices permutation graph.val.val.val graph.val.property second] at split
  change sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property =
    sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v = root))
      (invariantSubsetPermutation permutation (fixedSingletonPredicate permutation root fixed))
      (inducedRelation graph.val.val.val (fun v => v = root))
      (sccSourceInducedInvariant graph.val.property (fixedSingletonPredicate permutation root fixed)) +
    sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v ≠ root))
      (fixedRootComplementPermutation permutation root fixed)
      (degreeDiscreteEndpointRemove fixed graph).val.val (degreeDiscreteEndpointRemove fixed graph).property at split
  rw [degree_discrete_endpoint_singleton_orbit_count vertices permutation loops root fixed graph] at split
  exact split

theorem degree_discrete_endpoint_marked_sign_preserved (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root)
    (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property - 1) =
      AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed)
        (degreeDiscreteEndpointRemove fixed graph).val.val
        (degreeDiscreteEndpointRemove fixed graph).property) := by
  rw [degree_discrete_endpoint_entire_orbit_count vertices permutation loops root fixed graph]
  exact congrArg AlternatingSign (by omega)

theorem degree_discrete_endpoint_unmarked_sign_negated (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root)
    (graph : DegreeDiscreteEndpointGraph permutation loops root) :
    AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property) =
      -AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed)
        (degreeDiscreteEndpointRemove fixed graph).val.val
        (degreeDiscreteEndpointRemove fixed graph).property) := by
  rw [degree_discrete_endpoint_entire_orbit_count vertices permutation loops root fixed graph, Nat.add_comm 1]
  exact alternating_sign_succ _

theorem degree_discrete_endpoint_whole_marked_signed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    ((degreeDiscreteEndpointGraphListing vertices permutation loops root).elements.map (fun graph =>
      AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property - 1))).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed) loops :=
  weighted_sum_relabel_integer (degreeDiscreteEndpointGraphListing vertices permutation loops root)
    (rootedGraphInvariantListing (subtypeListing vertices (fun v => v ≠ root)) (sccSourceDiscreteFamily loops)
      (fixedRootComplementPermutation permutation root fixed))
    (degreeDiscreteEndpointLabels permutation loops root fixed) _ _
    (degree_discrete_endpoint_marked_sign_preserved vertices permutation loops root fixed)

theorem degree_discrete_endpoint_whole_unmarked_signed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    ((degreeDiscreteEndpointGraphListing vertices permutation loops root).elements.map (fun graph =>
      AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property))).sum =
      -sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed) loops := by
  have transported := weighted_sum_relabel_integer (degreeDiscreteEndpointGraphListing vertices permutation loops root)
    (rootedGraphInvariantListing (subtypeListing vertices (fun v => v ≠ root)) (sccSourceDiscreteFamily loops)
      (fixedRootComplementPermutation permutation root fixed))
    (degreeDiscreteEndpointLabels permutation loops root fixed)
    (fun graph => AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property))
    (fun graph => -AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v ≠ root))
      (fixedRootComplementPermutation permutation root fixed) graph.val.val graph.property))
    (degree_discrete_endpoint_unmarked_sign_negated vertices permutation loops root fixed)
  exact transported.trans (sum_map_neg_integer _ _)

abbrev DegreeDiscreteSinkGraph (permutation : LabelIso V V) (loops : Bool) (root : V) :=
  {graph : StrongSetFixedGraph permutation loops // Sink graph.val.val root}

def degreeDiscreteSinkSourceLabels (permutation : LabelIso V V) (loops : Bool) (root : V) :
    LabelIso (DegreeDiscreteSinkGraph permutation loops root) (DegreeDiscreteEndpointGraph permutation loops root) where
  forward graph := ⟨graph.val, degree_discrete_sink_is_source graph.val.val.property.2 graph.property⟩
  backward graph := ⟨graph.val, degree_discrete_source_is_sink graph.val.val.property.2 graph.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

def degreeDiscreteSinkLabels (permutation : LabelIso V V) (loops : Bool) (root : V)
    (fixed : permutation.forward root = root) :
    LabelIso (DegreeDiscreteSinkGraph permutation loops root)
      (StrongSetFixedGraph (fixedRootComplementPermutation permutation root fixed) loops) :=
  (degreeDiscreteSinkSourceLabels permutation loops root).trans
    (degreeDiscreteEndpointLabels permutation loops root fixed)

noncomputable def degreeDiscreteSinkGraphListing (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) :
    FiniteListing (DegreeDiscreteSinkGraph permutation loops root) :=
  subtypeListing (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation) _

theorem degree_discrete_sink_whole_marked_signed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    ((degreeDiscreteSinkGraphListing vertices permutation loops root).elements.map (fun graph =>
      AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property - 1))).sum =
      sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed) loops :=
  weighted_sum_relabel_integer (degreeDiscreteSinkGraphListing vertices permutation loops root)
    (rootedGraphInvariantListing (subtypeListing vertices (fun v => v ≠ root)) (sccSourceDiscreteFamily loops)
      (fixedRootComplementPermutation permutation root fixed))
    (degreeDiscreteSinkLabels permutation loops root fixed) _ _
    (fun graph => degree_discrete_endpoint_marked_sign_preserved vertices permutation loops root fixed
      ((degreeDiscreteSinkSourceLabels permutation loops root).forward graph))

theorem degree_discrete_sink_whole_unmarked_signed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    ((degreeDiscreteSinkGraphListing vertices permutation loops root).elements.map (fun graph =>
      AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property))).sum =
      -sccSourceDiscreteSignedCount (subtypeListing vertices (fun v => v ≠ root))
        (fixedRootComplementPermutation permutation root fixed) loops := by
  have transported := weighted_sum_relabel_integer (degreeDiscreteSinkGraphListing vertices permutation loops root)
    (rootedGraphInvariantListing (subtypeListing vertices (fun v => v ≠ root)) (sccSourceDiscreteFamily loops)
      (fixedRootComplementPermutation permutation root fixed))
    (degreeDiscreteSinkLabels permutation loops root fixed)
    (fun graph => AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property))
    (fun graph => -AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices (fun v => v ≠ root))
      (fixedRootComplementPermutation permutation root fixed) graph.val.val graph.property))
    (fun graph => degree_discrete_endpoint_unmarked_sign_negated vertices permutation loops root fixed
      ((degreeDiscreteSinkSourceLabels permutation loops root).forward graph))
  exact transported.trans (sum_map_neg_integer _ _)

theorem degree_discrete_sink_whole_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (root : V) (fixed : permutation.forward root = root) :
    finiteCardinality ⟨degreeDiscreteSinkGraphListing vertices permutation loops root⟩ =
      finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => v ≠ root))
        (sccSourceDiscreteFamily loops) (fixedRootComplementPermutation permutation root fixed)⟩ :=
  cardinality_bijection _ _ (degreeDiscreteSinkLabels permutation loops root fixed).forward
    (degreeDiscreteSinkLabels permutation loops root fixed).backward
    (degreeDiscreteSinkLabels permutation loops root fixed).left_inverse
    (degreeDiscreteSinkLabels permutation loops root fixed).right_inverse

end ReducibleFlow.Formal


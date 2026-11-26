module
public import RootedGraphHeaderExtraction
public import WeightedSelectionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem rooted_header_data_to_graph_injective {h : V} (vertices : FiniteListing V)
    (first second : RootedHeaderAssemblyData V h)
    (same : rootedHeaderDataToGraph vertices first = rootedHeaderDataToGraph vertices second) :
    first = second := by
  rcases first with ⟨p, regions, graph⟩
  rcases second with ⟨q, otherRegions, otherGraph⟩
  have relations : rootedHeaderAssemblyRelation p regions graph.val =
      rootedHeaderAssemblyRelation q otherRegions otherGraph.val := congrArg Subtype.val same
  have firstValid := rooted_header_assembly_valid vertices p regions graph
  have secondValid := rooted_header_assembly_valid vertices q otherRegions otherGraph
  have transported : RegionAssembly (rootedHeaderAssemblyRelation p regions graph.val) h
      (rootedHeaderOwner q) Subtype.val := relations.symm ▸ secondValid
  have owners : p.owner = q.owner := by
    funext v
    exact assembly_headers_unique (t := v) firstValid transported
  have partitions : p = q := rooted_header_partition_ext owners
  subst q
  have locals : regions = otherRegions := by
    funext c
    apply Subtype.ext
    funext a b
    apply propext
    exact (rooted_header_assembly_local_iff p regions graph.val c a b).symm.trans
      (((congrArg (fun E => E a.val b.val) relations).to_iff).trans
        (rooted_header_assembly_local_iff p otherRegions otherGraph.val c a b))
  subst otherRegions
  have graphs : graph = otherGraph := by
    apply Subtype.ext
    apply Subtype.ext
    funext tail c
    apply propext
    by_cases own : rootedHeaderOwner p tail = c
    · exact ⟨fun edge => False.elim (graph.val.property.1 tail c edge own),
        fun edge => False.elim (otherGraph.val.property.1 tail c edge own)⟩
    · exact (rooted_header_assembly_cross_iff p regions graph.val tail c own).symm.trans
        (((congrArg (fun E => E tail c.val) relations).to_iff).trans
          (rooted_header_assembly_cross_iff p regions otherGraph.val tail c own))
  subst otherGraph
  rfl

theorem rooted_header_data_roundtrip {h : V} (vertices : FiniteListing V)
    (data : RootedHeaderAssemblyData V h) :
    rootedGraphToHeaderData vertices (rootedHeaderDataToGraph vertices data) = data :=
  rooted_header_data_to_graph_injective vertices _ _
    (rooted_graph_header_graph_roundtrip vertices (rootedHeaderDataToGraph vertices data))

noncomputable def rootedHeaderAssemblyLabels {h : V} (vertices : FiniteListing V) :
    LabelIso (SimpleCoreFamily (RootedReducible h)) (RootedHeaderAssemblyData V h) where
  forward := rootedGraphToHeaderData vertices
  backward := rootedHeaderDataToGraph vertices
  left_inverse := rooted_graph_header_graph_roundtrip vertices
  right_inverse := rooted_header_data_roundtrip vertices

theorem rooted_header_assembly_count (vertices : FiniteListing V) (h : V) :
    simpleLabeledCount vertices (RootedReducible h) =
      finiteCardinality ⟨rootedHeaderAssemblyDataListing vertices h⟩ :=
  cardinality_bijection _ _ (rootedGraphToHeaderData vertices) (rootedHeaderDataToGraph vertices)
    (rooted_graph_header_graph_roundtrip vertices) (rooted_header_data_roundtrip vertices)

theorem rooted_header_assembly_weighted_count {h : V} (vertices : FiniteListing V)
    (weight : SimpleCoreFamily (RootedReducible h) → Int) :
    ((Classical.choice (core_family_finite vertices (RootedReducible h))).elements.map weight).sum =
      ((rootedHeaderAssemblyDataListing vertices h).elements.map
        (fun data => weight (rootedHeaderDataToGraph vertices data))).sum :=
  weighted_sum_relabel_integer _ _ (rootedHeaderAssemblyLabels vertices) _ _
    (fun graph => (congrArg weight (rooted_graph_header_graph_roundtrip vertices graph)).symm)

end ReducibleFlow.Formal


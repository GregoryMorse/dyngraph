module
public import SourceCorePoolExtraction
public import WeightedSelectionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_region_assembly_to_core_injective {h : V} (vertices : FiniteListing V)
    (first second : SourcePoolRegionAssembly V h)
    (same : sourcePoolRegionAssemblyToCore vertices first = sourcePoolRegionAssemblyToCore vertices second) :
    first = second := by
  rcases first with ⟨p, regions, graph⟩
  rcases second with ⟨q, otherRegions, otherGraph⟩
  have relations : sourcePoolAssemblyRelation p regions graph.val =
      sourcePoolAssemblyRelation q otherRegions otherGraph.val := congrArg Subtype.val same
  have firstValid := source_pool_assembly_valid vertices p regions graph
  have secondValid := source_pool_assembly_valid vertices q otherRegions otherGraph
  have transported : RegionAssembly (sourcePoolAssemblyRelation p regions graph.val) h
      (sourcePoolAssemblyLabel q) (sourcePoolAssemblyHeader q) := relations.symm ▸ secondValid
  have owners : p.owner = q.owner := by
    funext v
    have unique := assembly_headers_unique (t := v) firstValid transported
    simpa only [source_pool_assembly_header_label] using unique
  have partitions : p = q := pointed_partition_ext owners
  subst q
  have locals : regions = otherRegions := by
    funext c
    apply Subtype.ext
    funext a b
    apply propext
    exact (source_pool_assembly_local_iff p regions graph.val c a b).symm.trans
      (((congrArg (fun E => E a.val b.val) relations).to_iff).trans
        (source_pool_assembly_local_iff p otherRegions otherGraph.val c a b))
  subst otherRegions
  have graphs : graph = otherGraph := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext tail c
      apply propext
      by_cases own : regionAssemblyHeaderOwner p tail = c
      · exact ⟨fun edge => False.elim (graph.val.fst.property.1 tail c edge own),
          fun edge => False.elim (otherGraph.val.fst.property.1 tail c edge own)⟩
      · exact (source_pool_assembly_cross_edge_iff p regions graph.val tail c own).symm.trans
          (((congrArg (fun E => E tail.val c.val) relations).to_iff).trans
            (source_pool_assembly_cross_edge_iff p regions otherGraph.val tail c own))
    · funext tag c
      cases tag
      apply propext
      exact (source_pool_assembly_root_edge_iff p regions graph.val c).symm.trans
        (((congrArg (fun E => E h c.val) relations).to_iff).trans
          (source_pool_assembly_root_edge_iff p regions otherGraph.val c))
  subst otherGraph
  rfl

theorem source_core_pool_assembly_roundtrip {h : V} (vertices : FiniteListing V)
    (data : SourcePoolRegionAssembly V h) :
    sourceCoreToPoolRegionAssembly vertices (sourcePoolRegionAssemblyToCore vertices data) = data :=
  source_pool_region_assembly_to_core_injective vertices _ _
    (source_core_pool_core_roundtrip vertices (sourcePoolRegionAssemblyToCore vertices data))

noncomputable def sourceCorePoolAssemblyLabels {h : V} (vertices : FiniteListing V) :
    LabelIso (RootSourceCore V h) (SourcePoolRegionAssembly V h) where
  forward := sourceCoreToPoolRegionAssembly vertices
  backward := sourcePoolRegionAssemblyToCore vertices
  left_inverse := source_core_pool_core_roundtrip vertices
  right_inverse := source_core_pool_assembly_roundtrip vertices

theorem source_core_pool_assembly_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨rootSourceCoreListing vertices h⟩ =
      finiteCardinality ⟨sourcePoolRegionAssemblyListing vertices h⟩ :=
  cardinality_bijection _ _ (sourceCoreToPoolRegionAssembly vertices) (sourcePoolRegionAssemblyToCore vertices)
    (source_core_pool_core_roundtrip vertices) (source_core_pool_assembly_roundtrip vertices)

theorem source_core_pool_assembly_weighted_count {h : V} (vertices : FiniteListing V)
    (weight : RootSourceCore V h → Int) :
    ((rootSourceCoreListing vertices h).elements.map weight).sum =
      ((sourcePoolRegionAssemblyListing vertices h).elements.map
        (fun data => weight (sourcePoolRegionAssemblyToCore vertices data))).sum :=
  weighted_sum_relabel_integer _ _ (sourceCorePoolAssemblyLabels vertices) _ _
    (fun core => (congrArg weight (source_core_pool_core_roundtrip vertices core)).symm)

end ReducibleFlow.Formal


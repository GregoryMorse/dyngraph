module
public import CoReachSinkAssemblies
public import SourcePoolSinkReturns
public import FlatStrongStructure

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_sink_co_reach_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition))
    (bits : {v // v ≠ h} → Prop) :
    (∀ head, SinkPoolCoReached (graph, bits) head) ↔ CoversPartitionSinks partition graph.val bits := by
  constructor
  · intro reached head atSink
    obtain ⟨target, ⟨tail, owner, selected⟩, path⟩ := reached head
    have same : target = head := reach_from_sink_eq atSink path
    exact ⟨tail, (congrArg Subtype.val (owner.trans same)), selected⟩
  · intro covered head
    obtain ⟨sink, atSink, path⟩ := dag_reaches_sink (partitionRootListing vertices partition)
      graph.val.fst.property.2 head
    obtain ⟨tail, owner, selected⟩ := covered sink atSink
    exact ⟨sink, ⟨tail, Subtype.ext owner, selected⟩, path⟩

abbrev SourceCoReachSinkData (V : Type u) (h : V) :=
  {data : SourcePoolRegionAssembly V h × ({v // v ≠ h} → Prop) //
    ∀ head, SinkPoolCoReached (data.fst.snd.snd, data.snd) head}

noncomputable def sourceCoReachSinkDataListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SourceCoReachSinkData V h) :=
  subtypeListing (productListing (sourcePoolRegionAssemblyListing vertices h)
    (predicateListing (subtypeListing vertices (fun v => v ≠ h)).elements
      (subtypeListing vertices (fun v => v ≠ h)).complete)) _

def sourceCoSinkDataToRootRegionData (vertices : FiniteListing V) {h : V}
    (data : SourceCoReachSinkData V h) : RootRegionData V h :=
  ⟨(sourcePoolRegionAssemblyToCore vertices data.val.fst, data.val.snd),
    (source_pool_assembly_return_coverage_iff vertices data.val.fst.fst data.val.fst.snd.fst
      data.val.fst.snd.snd data.val.snd).mpr
      ((source_pool_sink_co_reach_iff vertices data.val.fst.fst data.val.fst.snd.snd data.val.snd).mp data.property)⟩

noncomputable def rootRegionDataToSourceCoSinkData (vertices : FiniteListing V) {h : V}
    (data : RootRegionData V h) : SourceCoReachSinkData V h := by
  let base := sourceCoreToPoolRegionAssembly vertices data.val.fst
  refine ⟨(base, data.val.snd), ?_⟩
  apply (source_pool_sink_co_reach_iff vertices base.fst base.snd.snd data.val.snd).mpr
  apply (source_pool_assembly_return_coverage_iff vertices base.fst base.snd.fst base.snd.snd data.val.snd).mp
  have exactCore := congrArg Subtype.val (source_core_pool_core_roundtrip vertices data.val.fst)
  change CoversProperSinks (sourcePoolRegionAssemblyToCore vertices base).val h data.val.snd
  rw [exactCore]
  exact data.property

theorem source_co_sink_data_root_data_source (vertices : FiniteListing V) {h : V}
    (data : SourceCoReachSinkData V h) :
    rootRegionDataToSourceCoSinkData vertices (sourceCoSinkDataToRootRegionData vertices data) = data :=
  Subtype.ext (Prod.ext (source_core_pool_assembly_roundtrip vertices data.val.fst) rfl)

theorem root_data_source_co_sink_data_root (vertices : FiniteListing V) {h : V}
    (data : RootRegionData V h) :
    sourceCoSinkDataToRootRegionData vertices (rootRegionDataToSourceCoSinkData vertices data) = data :=
  Subtype.ext (Prod.ext (source_core_pool_core_roundtrip vertices data.val.fst) rfl)

abbrev SourceCoReachSinkAssembly (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => PartitionCoReachSinkAssembly Unit partition)

noncomputable def sourceCoReachSinkAssemblyListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SourceCoReachSinkAssembly V h) :=
  sigmaListing (pointedPartitionListing vertices h) (partitionCoReachSinkAssemblyListing unitListing vertices)

def sourceCoSinkAssemblyToData {h : V} (data : SourceCoReachSinkAssembly V h) : SourceCoReachSinkData V h :=
  ⟨(⟨data.fst, data.snd.fst, data.snd.snd.val.fst⟩, data.snd.snd.val.snd), data.snd.snd.property⟩

def sourceCoSinkDataToAssembly {h : V} (data : SourceCoReachSinkData V h) : SourceCoReachSinkAssembly V h :=
  ⟨data.val.fst.fst, data.val.fst.snd.fst, ⟨(data.val.fst.snd.snd, data.val.snd), data.property⟩⟩

theorem source_co_sink_assembly_data_assembly {h : V} (data : SourceCoReachSinkAssembly V h) :
    sourceCoSinkDataToAssembly (sourceCoSinkAssemblyToData data) = data := by
  rcases data with ⟨partition, regions, ⟨graph, bits⟩, reached⟩
  rfl

theorem source_co_sink_data_assembly_data {h : V} (data : SourceCoReachSinkData V h) :
    sourceCoSinkAssemblyToData (sourceCoSinkDataToAssembly data) = data := by
  rcases data with ⟨⟨⟨partition, regions, graph⟩, bits⟩, reached⟩
  rfl

theorem source_co_reach_sink_assembly_region_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨sourceCoReachSinkAssemblyListing vertices h⟩ =
      finiteCardinality ⟨strongRootedGraphListing vertices h⟩ := by
  rw [cardinality_bijection _ ⟨sourceCoReachSinkDataListing vertices h⟩
    sourceCoSinkAssemblyToData sourceCoSinkDataToAssembly source_co_sink_assembly_data_assembly
      source_co_sink_data_assembly_data,
    cardinality_bijection _ ⟨rootRegionDataListing vertices h⟩
      (sourceCoSinkDataToRootRegionData vertices) (rootRegionDataToSourceCoSinkData vertices)
      (source_co_sink_data_root_data_source vertices) (root_data_source_co_sink_data_root vertices),
    ← root_region_data_count vertices h]

end ReducibleFlow.Formal


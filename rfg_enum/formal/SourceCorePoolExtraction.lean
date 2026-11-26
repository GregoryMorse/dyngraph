module
public import SourceCorePartition
public import OneFeederAssemblyReach

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def sourceCoreHeaderEdges {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    (tail : {v : V // v ≠ h}) (c : PartitionRoot (sourceCorePartition vertices core)) : Prop :=
  core.val tail.val c.val ∧ (sourceCorePartition vertices core).owner tail.val ≠ c.val

theorem source_core_header_condensation_projects {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    (first second : PartitionRoot (sourceCorePartition vertices core))
    (edge : headerCondensation (regionAssemblyHeaderOwner (sourceCorePartition vertices core))
      (sourceCoreHeaderEdges vertices core) first second) :
    BlockCross core.val (componentOf core.val) (componentOf core.val first.val) (componentOf core.val second.val) := by
  obtain ⟨tail, owner, cross⟩ := edge
  have same : componentOf core.val tail.val = componentOf core.val first.val :=
    (source_core_partition_fiber_iff vertices core first tail.val).mp (congrArg Subtype.val owner)
  have different : componentOf core.val tail.val ≠ componentOf core.val second.val := fun eq =>
    cross.2 ((source_core_partition_fiber_iff vertices core second tail.val).mpr eq)
  exact ⟨fun eq => different (same.trans eq), tail.val, second.val, same, rfl, cross.1⟩

noncomputable def sourceCoreUnrestrictedPoolGraph {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    PoolHeaderGraph Unit (regionAssemblyHeaderOwner (sourceCorePartition vertices core)) :=
  (⟨sourceCoreHeaderEdges vertices core,
    (fun tail c edge same => edge.2 (congrArg Subtype.val same)), by
      intro first second edge back
      exact condensation_acyclic core.val _ _ (source_core_header_condensation_projects vertices core first second edge)
        (reach_map (fun c => componentOf core.val c.val)
          (source_core_header_condensation_projects vertices core) back)⟩,
    fun _ c => core.val h c.val)

theorem source_core_cross_targets_owner {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h)
    {a b : V} (edge : core.val a b)
    (different : (sourceCorePartition vertices core).owner a ≠ (sourceCorePartition vertices core).owner b) :
    b = (sourceCorePartition vertices core).owner b := by
  apply (source_core_canonical_assembly vertices core).entry a b edge
  intro same
  exact different (congrArg (sourceCoreCanonicalHeader vertices core) same)

theorem source_core_pool_relation_reconstructed {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    sourcePoolAssemblyRelation (sourceCorePartition vertices core) (sourceCoreRegions vertices core)
      (sourceCoreUnrestrictedPoolGraph vertices core) = core.val := by
  funext a b
  apply propext
  constructor
  · intro edge
    rcases edge with ⟨root, c, feed, head⟩ | ⟨c, first, second, left, right, localEdge⟩ | ⟨tail, c, left, right, cross⟩
    · change core.val h c.val at feed
      have targetEdge : core.val h b := (congrArg (fun target => core.val h target) head).mpr feed
      exact (congrArg (fun source => core.val source b) root).mpr targetEdge
    · simpa only [left, right] using ((source_core_region_edge_iff vertices core c first second).mp localEdge)
    · simpa only [left, right] using cross.1
  · intro edge
    let partition := sourceCorePartition vertices core
    have proper : b ≠ h := fun same => core.property.2.2.1 a (same ▸ edge)
    let c := partitionBlock partition b proper
    by_cases root : a = h
    · have different : partition.owner a ≠ partition.owner b := by
        rw [root, partition.root]
        exact Ne.symm (partition.noRoot b proper)
      have head := source_core_cross_targets_owner vertices core edge different
      refine Or.inl ⟨root, c, ?_, head⟩
      change core.val h (partition.owner b)
      have targetEdge : core.val a (partition.owner b) :=
        (congrArg (fun target => core.val a target) head).mp edge
      exact (congrArg (fun source => core.val source (partition.owner b)) root).mp targetEdge
    · by_cases same : partition.owner a = partition.owner b
      · let first : PartitionFiber partition c := ⟨a, same⟩
        let second : PartitionFiber partition c := ⟨b, rfl⟩
        exact Or.inr (Or.inl ⟨c, first, second, rfl, rfl,
          (source_core_region_edge_iff vertices core c first second).mpr edge⟩)
      · let tail : {v : V // v ≠ h} := ⟨a, root⟩
        have head := source_core_cross_targets_owner vertices core edge same
        refine Or.inr (Or.inr ⟨tail, c, rfl, head, ?_⟩)
        exact ⟨(congrArg (fun target => core.val a target) head).mp edge, same⟩

noncomputable def sourceCorePoolGraph {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner (sourceCorePartition vertices core)) :=
  ⟨sourceCoreUnrestrictedPoolGraph vertices core, by
    intro c
    apply source_pool_assembly_root_reach_implies_pool (sourceCorePartition vertices core) (sourceCoreRegions vertices core)
    rw [source_core_pool_relation_reconstructed]
    exact core.property.1 c.val⟩

abbrev SourcePoolRegionAssembly (V : Type u) (h : V) :=
  Sigma (fun partition : PointedPartition V h => PartitionReachablePoolAssembly Unit partition)

noncomputable def sourcePoolRegionAssemblyListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (SourcePoolRegionAssembly V h) :=
  sigmaListing (pointedPartitionListing vertices h) (partitionReachablePoolAssemblyListing unitListing vertices)

def sourcePoolRegionAssemblyToCore {h : V} (vertices : FiniteListing V) (data : SourcePoolRegionAssembly V h) :
    RootSourceCore V h := sourcePoolAssemblyToCore vertices data.fst data.snd.fst data.snd.snd

noncomputable def sourceCoreToPoolRegionAssembly {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    SourcePoolRegionAssembly V h :=
  ⟨sourceCorePartition vertices core, sourceCoreRegions vertices core, sourceCorePoolGraph vertices core⟩

theorem source_core_pool_core_roundtrip {h : V} (vertices : FiniteListing V) (core : RootSourceCore V h) :
    sourcePoolRegionAssemblyToCore vertices (sourceCoreToPoolRegionAssembly vertices core) = core :=
  Subtype.ext (source_core_pool_relation_reconstructed vertices core)

end ReducibleFlow.Formal


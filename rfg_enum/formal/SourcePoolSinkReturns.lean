module
public import SourceCorePoolBijection
public import RegionCountFormula

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem source_pool_assembly_sink_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (c : PartitionRoot partition) :
    SinkSCC (sourcePoolAssemblyToCore vertices partition regions graph).val c.val ↔
      Sink (headerCondensation (regionAssemblyHeaderOwner partition) graph.val.fst.val) c := by
  let core := sourcePoolAssemblyToCore vertices partition regions graph
  have scc := source_pool_assembly_actual_scc_iff vertices partition regions graph
  constructor
  · intro sink d edge
    obtain ⟨tail, owner, cross⟩ := edge
    have own : partition.owner tail.val = c.val := congrArg Subtype.val owner
    have different : c ≠ d := fun same => graph.val.fst.property.1 tail d cross (owner.trans same)
    have inside : SameSCC core.val c.val tail.val := (scc c.val tail.val).mpr (c.property.2.trans own.symm)
    have outside : ¬ SameSCC core.val c.val d.val := by
      intro same
      exact different (Subtype.ext (c.property.2.symm.trans (((scc c.val d.val).mp same).trans d.property.2)))
    exact sink tail.val d.val inside outside
      (Or.inr (Or.inr ⟨tail, d, rfl, rfl, cross⟩))
  · intro sink a b inside outside edge
    have own : partition.owner a = c.val := ((scc c.val a).mp inside).symm.trans c.property.2
    have different : partition.owner b ≠ c.val := fun same => outside
      ((scc c.val b).mpr (c.property.2.trans same.symm))
    rcases edge with ⟨root, _⟩ | ⟨d, first, second, left, right, _⟩ | ⟨tail, d, left, right, cross⟩
    · have impossible : h = c.val := partition.root.symm.trans ((congrArg partition.owner root).symm.trans own)
      exact c.property.1 impossible.symm
    · exact different ((congrArg partition.owner right).trans
        (second.property.trans (first.property.symm.trans ((congrArg partition.owner left).symm.trans own))))
    · have owner : regionAssemblyHeaderOwner partition tail = c :=
        Subtype.ext ((congrArg partition.owner left).symm.trans own)
      exact sink d ⟨tail, owner, cross⟩

def CoversPartitionSinks {h : V} (partition : PointedPartition V h)
    (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (bits : {v : V // v ≠ h} → Prop) : Prop :=
  ∀ c : PartitionRoot partition, Sink (headerCondensation (regionAssemblyHeaderOwner partition) graph.fst.val) c →
    ∃ v : {v : V // v ≠ h}, partition.owner v.val = c.val ∧ bits v

theorem source_pool_assembly_return_coverage_iff {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) (bits : {v : V // v ≠ h} → Prop) :
    CoversProperSinks (sourcePoolAssemblyToCore vertices partition regions graph).val h bits ↔
      CoversPartitionSinks partition graph.val bits := by
  let core := sourcePoolAssemblyToCore vertices partition regions graph
  have scc := source_pool_assembly_actual_scc_iff vertices partition regions graph
  constructor
  · intro covers c sink
    obtain ⟨v, member, bit⟩ := covers c.val c.property.1
      ((source_pool_assembly_sink_iff vertices partition regions graph c).mpr sink)
    exact ⟨v, ((scc c.val v.val).mp member).symm.trans c.property.2, bit⟩
  · intro covers t proper sink
    let c := partitionBlock partition t proper
    have atHeader : SinkSCC core.val c.val := by
      intro a b member outside edge
      have first : SameSCC core.val t a := (scc t a).mpr
        (c.property.2.symm.trans ((scc c.val a).mp member))
      have second : ¬ SameSCC core.val t b := fun same => outside
        ((scc c.val b).mpr (c.property.2.trans ((scc t b).mp same)))
      exact sink a b first second edge
    obtain ⟨v, member, bit⟩ := covers c
      ((source_pool_assembly_sink_iff vertices partition regions graph c).mp atHeader)
    exact ⟨v, (scc t v.val).mpr member.symm, bit⟩

noncomputable def partitionSinkReturnBitsListing {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (graph : PoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    FiniteListing {bits : {v : V // v ≠ h} → Prop // CoversPartitionSinks partition graph bits} :=
  let proper := subtypeListing vertices (fun v => v ≠ h)
  subtypeListing (predicateListing proper.elements proper.complete) _

theorem source_pool_assembly_return_count {h : V} (vertices : FiniteListing V)
    (partition : PointedPartition V h) (regions : PartitionRegions partition)
    (graph : ReachablePoolHeaderGraph Unit (regionAssemblyHeaderOwner partition)) :
    finiteCardinality ⟨sinkReturnBitsListing vertices (sourcePoolAssemblyToCore vertices partition regions graph).val h⟩ =
      finiteCardinality ⟨partitionSinkReturnBitsListing vertices partition graph.val⟩ :=
  cardinality_bijection _ _
    (fun bits => ⟨bits.val, (source_pool_assembly_return_coverage_iff vertices partition regions graph bits.val).mp bits.property⟩)
    (fun bits => ⟨bits.val, (source_pool_assembly_return_coverage_iff vertices partition regions graph bits.val).mpr bits.property⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

theorem source_pool_assembly_return_weight {h : V} (vertices : FiniteListing V)
    (nontrivial : ∃ v, v ≠ h) (data : SourcePoolRegionAssembly V h) :
    coreReturnWeight vertices (sourcePoolRegionAssemblyToCore vertices data) =
      finiteCardinality ⟨partitionSinkReturnBitsListing vertices data.fst data.snd.snd.val⟩ :=
  (core_return_weight_count vertices nontrivial (sourcePoolRegionAssemblyToCore vertices data)).symm.trans
    (source_pool_assembly_return_count vertices data.fst data.snd.fst data.snd.snd)

end ReducibleFlow.Formal


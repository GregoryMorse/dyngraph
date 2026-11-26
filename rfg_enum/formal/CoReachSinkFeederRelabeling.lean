module
public import CoReachSinkAssemblyRelabeling
public import PoolFeederRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u c p q
variable {V : Type u} {C : Type c} {P : Type p} {Q : Type q}

def reindexCoReachSinkPoolFeeders {owner : V → C} (labels : LabelIso P Q)
    (graph : CoReachSinkPoolHeaderGraph P owner) : CoReachSinkPoolHeaderGraph Q owner :=
  ⟨(reindexReachablePoolFeeders labels graph.val.fst, graph.val.snd), graph.property⟩

theorem reindex_co_reach_sink_pool_feeders_roundtrip {owner : V → C} (labels : LabelIso P Q)
    (graph : CoReachSinkPoolHeaderGraph P owner) :
    reindexCoReachSinkPoolFeeders labels.symm (reindexCoReachSinkPoolFeeders labels graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact reindex_pool_feeders_roundtrip labels graph.val.fst.val
  · rfl

theorem partition_co_reach_sink_feeder_count {h : V} (first : FiniteListing P) (second : FiniteListing Q)
    (labels : LabelIso P Q) (vertices : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionCoReachSinkAssemblyListing first vertices partition⟩ =
      finiteCardinality ⟨partitionCoReachSinkAssemblyListing second vertices partition⟩ := by
  rw [partition_co_reach_sink_assembly_count first vertices partition,
    partition_co_reach_sink_assembly_count second vertices partition]
  apply congrArg (fun count => blockWeight StrongRootNumber vertices partition * count)
  exact cardinality_bijection _ _ (reindexCoReachSinkPoolFeeders labels) (reindexCoReachSinkPoolFeeders labels.symm)
    (reindex_co_reach_sink_pool_feeders_roundtrip labels) (reindex_co_reach_sink_pool_feeders_roundtrip labels.symm)

end ReducibleFlow.Formal


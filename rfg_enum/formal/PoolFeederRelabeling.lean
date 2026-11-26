module
public import MarkedSinkFeederRelabeling
public import PooledAssemblyRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u c p q
variable {V : Type u} {C : Type c} {P : Type p} {Q : Type q}

def reindexPoolFeeders {owner : V → C} (labels : LabelIso P Q)
    (graph : PoolHeaderGraph P owner) : PoolHeaderGraph Q owner :=
  (graph.fst, fun pool head => graph.snd (labels.backward pool) head)

theorem reindex_pool_feeders_reached_iff {owner : V → C}
    (labels : LabelIso P Q) (graph : PoolHeaderGraph P owner) (head : C) :
    PoolHeaderReached (reindexPoolFeeders labels graph) head ↔ PoolHeaderReached graph head := by
  constructor
  · rintro ⟨pool, start, feed, path⟩
    exact ⟨labels.backward pool, start, feed, path⟩
  · rintro ⟨pool, start, feed, path⟩
    refine ⟨labels.forward pool, start, ?_, path⟩
    change graph.snd (labels.backward (labels.forward pool)) start
    rw [labels.left_inverse]
    exact feed

theorem reindex_pool_feeders_roundtrip {owner : V → C}
    (labels : LabelIso P Q) (graph : PoolHeaderGraph P owner) :
    reindexPoolFeeders labels.symm (reindexPoolFeeders labels graph) = graph := by
  apply Prod.ext
  · rfl
  · funext pool head
    change graph.snd (labels.backward (labels.forward pool)) head = graph.snd pool head
    rw [labels.left_inverse]

def reindexReachablePoolFeeders {owner : V → C} (labels : LabelIso P Q)
    (graph : ReachablePoolHeaderGraph P owner) : ReachablePoolHeaderGraph Q owner :=
  ⟨reindexPoolFeeders labels graph.val,
    fun head => (reindex_pool_feeders_reached_iff labels graph.val head).mpr (graph.property head)⟩

def reachablePoolFeederLabels {owner : V → C} (labels : LabelIso P Q) :
    LabelIso (ReachablePoolHeaderGraph P owner) (ReachablePoolHeaderGraph Q owner) where
  forward := reindexReachablePoolFeeders labels
  backward := reindexReachablePoolFeeders labels.symm
  left_inverse := fun graph => Subtype.ext (reindex_pool_feeders_roundtrip labels graph.val)
  right_inverse := fun graph => Subtype.ext (reindex_pool_feeders_roundtrip labels.symm graph.val)

theorem partition_reachable_pool_feeder_count {h : V} (first : FiniteListing P) (second : FiniteListing Q)
    (labels : LabelIso P Q) (vertices : FiniteListing V) (partition : PointedPartition V h) :
    finiteCardinality ⟨partitionReachablePoolAssemblyListing first vertices partition⟩ =
      finiteCardinality ⟨partitionReachablePoolAssemblyListing second vertices partition⟩ := by
  rw [partition_reachable_pool_assembly_count first vertices partition,
    partition_reachable_pool_assembly_count second vertices partition]
  apply congrArg (fun count => blockWeight StrongRootNumber vertices partition * count)
  let iso := reachablePoolFeederLabels (owner := regionAssemblyHeaderOwner partition) labels
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem region_reachable_pool_feeder_count {h : V} (first : FiniteListing P) (second : FiniteListing Q)
    (labels : LabelIso P Q) (vertices : FiniteListing V) (k : Nat) :
    finiteCardinality ⟨regionReachablePoolAssemblyListing first vertices h k⟩ =
      finiteCardinality ⟨regionReachablePoolAssemblyListing second vertices h k⟩ := by
  classical
  rw [region_reachable_pool_partition_sum first vertices h k, region_reachable_pool_partition_sum second vertices h k]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [partition_reachable_pool_feeder_count first second labels vertices partition]

end ReducibleFlow.Formal


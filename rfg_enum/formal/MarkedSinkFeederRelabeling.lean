module
public import MarkedReachableAssemblyNumbers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u c p q
variable {V : Type u} {C : Type c} {P : Type p} {Q : Type q}

def reindexMarkedSinkFeeders {owner : V → C} {marked : C → Prop} (labels : LabelIso P Q)
    (graph : MarkedSinkPoolHeaderGraph P owner marked) : MarkedSinkPoolHeaderGraph Q owner marked :=
  (graph.fst, fun pool head => graph.snd (labels.backward pool) head)

theorem reindex_marked_sink_feeders_reached_iff {owner : V → C} {marked : C → Prop}
    (labels : LabelIso P Q) (graph : MarkedSinkPoolHeaderGraph P owner marked) (head : C) :
    PoolHeaderReached (forgetMarkedSinkPoolGraph (reindexMarkedSinkFeeders labels graph)) head ↔
      PoolHeaderReached (forgetMarkedSinkPoolGraph graph) head := by
  constructor
  · rintro ⟨pool, start, feed, path⟩
    exact ⟨labels.backward pool, start, feed, path⟩
  · rintro ⟨pool, start, feed, path⟩
    refine ⟨labels.forward pool, start, ?_, path⟩
    change graph.snd (labels.backward (labels.forward pool)) start
    rw [labels.left_inverse]
    exact feed

theorem reindex_marked_sink_feeders_roundtrip {owner : V → C} {marked : C → Prop}
    (labels : LabelIso P Q) (graph : MarkedSinkPoolHeaderGraph P owner marked) :
    reindexMarkedSinkFeeders labels.symm (reindexMarkedSinkFeeders labels graph) = graph := by
  apply Prod.ext
  · rfl
  · funext pool head
    change graph.snd (labels.backward (labels.forward pool)) head = graph.snd pool head
    rw [labels.left_inverse]

def reindexReachableMarkedSinkFeeders {owner : V → C} {marked : C → Prop} (labels : LabelIso P Q)
    (graph : ReachableMarkedSinkPoolHeaderGraph P owner marked) : ReachableMarkedSinkPoolHeaderGraph Q owner marked :=
  ⟨reindexMarkedSinkFeeders labels graph.val,
    fun head => (reindex_marked_sink_feeders_reached_iff labels graph.val head).mpr (graph.property head)⟩

def reachableMarkedSinkFeederLabels {owner : V → C} {marked : C → Prop} (labels : LabelIso P Q) :
    LabelIso (ReachableMarkedSinkPoolHeaderGraph P owner marked) (ReachableMarkedSinkPoolHeaderGraph Q owner marked) where
  forward := reindexReachableMarkedSinkFeeders labels
  backward := reindexReachableMarkedSinkFeeders labels.symm
  left_inverse := fun graph => Subtype.ext (reindex_marked_sink_feeders_roundtrip labels graph.val)
  right_inverse := fun graph => Subtype.ext (reindex_marked_sink_feeders_roundtrip labels.symm graph.val)

theorem partition_reachable_marked_sink_feeder_count {h : V} (first : FiniteListing P) (second : FiniteListing Q)
    (labels : LabelIso P Q) (vertices : FiniteListing V) (partition : PointedPartition V h)
    (marked : PartitionRoot partition → Prop) :
    finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing first vertices partition marked⟩ =
      finiteCardinality ⟨partitionReachableMarkedSinkPoolAssemblyListing second vertices partition marked⟩ := by
  rw [partition_reachable_marked_sink_pool_assembly_count first vertices partition marked,
    partition_reachable_marked_sink_pool_assembly_count second vertices partition marked]
  apply congrArg (fun count => blockWeight StrongRootNumber vertices partition * count)
  let iso := reachableMarkedSinkFeederLabels (owner := regionAssemblyHeaderOwner partition) (marked := marked) labels
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem fixed_reachable_marked_sink_feeder_count {h : V} (first : FiniteListing P) (second : FiniteListing Q)
    (labels : LabelIso P Q) (vertices : FiniteListing V) (marked : V → Prop) (k : Nat) :
    fixedReachableMarkedSinkPoolAssemblyCount first vertices h marked k =
      fixedReachableMarkedSinkPoolAssemblyCount second vertices h marked k := by
  rw [fixed_reachable_marked_sink_pool_partition_sum, fixed_reachable_marked_sink_pool_partition_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  unfold fixedReachableMarkedSinkPoolPartitionWeight
  rw [partition_reachable_marked_sink_feeder_count first second labels vertices partition.val]

def unitFinOneLabels : LabelIso Unit (Fin 1) where
  forward := fun _ => ⟨0, by omega⟩
  backward := fun _ => ()
  left_inverse := by intro tag; cases tag; rfl
  right_inverse := by intro tag; apply Fin.ext; omega

theorem fixed_reachable_one_feeder_count_by_color_sizes {h : V} {marked : V → Prop}
    (outside : ¬ marked h) (vertices : FiniteListing V) (k : Nat) :
    fixedReachableMarkedSinkPoolAssemblyCount unitListing vertices h marked k =
      MarkedReachableAssemblyNumber 1 ((splitComplementListing vertices marked).elements.length - 1)
        (splitSelectedListing vertices marked).elements.length k :=
  (fixed_reachable_marked_sink_feeder_count unitListing (finListing 1) unitFinOneLabels vertices marked k).trans
    (fixed_reachable_marked_sink_pool_count_by_color_sizes outside 1 vertices k)

end ReducibleFlow.Formal


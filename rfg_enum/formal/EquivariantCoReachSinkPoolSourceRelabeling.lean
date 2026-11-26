module
public import EquivariantCoReachSinkInventoryRelabeling
public import EquivariantPoolSourceRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p q
variable {V : Type u} {I : Type w} {P : Type p} {Q : Type q}

def reindexEquivariantCoReachSinkPoolFeeders (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (graph : EquivariantCoReachSinkPoolHeaderGraph owner tail head first) :
    EquivariantCoReachSinkPoolHeaderGraph owner tail head second :=
  ⟨(reindexEquivariantReachablePoolFeeders owner tail head labels first second commutes graph.val.fst,
    graph.val.snd), fun head => graph.property head⟩

theorem reindex_equivariant_coreach_sink_pool_roundtrip (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (graph : EquivariantCoReachSinkPoolHeaderGraph owner tail head first) :
    reindexEquivariantCoReachSinkPoolFeeders owner tail head labels.symm second first
      (conjugate_backward_commutes labels first second commutes)
      (reindexEquivariantCoReachSinkPoolFeeders owner tail head labels first second commutes graph) = graph := by
  apply Subtype.ext
  apply Prod.ext
  · exact Subtype.ext (Subtype.ext (reindex_pool_feeders_roundtrip labels graph.val.fst.val.val))
  · rfl

def equivariantCoReachSinkPoolSourceLabels (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool)) :
    LabelIso (EquivariantCoReachSinkPoolHeaderGraph owner tail head first)
      (EquivariantCoReachSinkPoolHeaderGraph owner tail head second) where
  forward := reindexEquivariantCoReachSinkPoolFeeders owner tail head labels first second commutes
  backward := reindexEquivariantCoReachSinkPoolFeeders owner tail head labels.symm second first
    (conjugate_backward_commutes labels first second commutes)
  left_inverse := reindex_equivariant_coreach_sink_pool_roundtrip owner tail head labels first second commutes
  right_inverse := reindex_equivariant_coreach_sink_pool_roundtrip owner tail head labels.symm second first
    (conjugate_backward_commutes labels first second commutes)

theorem equivariant_coreach_sink_pool_count_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (labels : LabelIso P Q)
    (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool)) :
    finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing source tails heads owner tail head first⟩ =
      finiteCardinality ⟨equivariantCoReachSinkPoolHeaderGraphListing target tails heads owner tail head second⟩ := by
  let iso := equivariantCoReachSinkPoolSourceLabels owner tail head labels first second commutes
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem equivariant_partition_coreach_sink_core_number_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    EquivariantPartitionCoReachSinkCoreNumber source first vertices partition =
      EquivariantPartitionCoReachSinkCoreNumber target second vertices partition :=
  equivariant_coreach_sink_pool_count_pool_relabel source target vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) labels first second commutes

theorem equivariant_coreach_sink_inventory_number_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantCoReachSinkInventoryNumber source first vertices permutation inventory =
      EquivariantCoReachSinkInventoryNumber target second vertices permutation inventory := by
  classical
  rw [equivariant_coreach_sink_inventory_decorated_partition_sum source first vertices permutation inventory,
    equivariant_coreach_sink_inventory_decorated_partition_sum target second vertices permutation inventory]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [equivariant_partition_coreach_sink_core_number_pool_relabel source target labels first second commutes vertices partition]

end ReducibleFlow.Formal


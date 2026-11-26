module
public import EquivariantReachableInventoryRelabeling
public import PoolFeederRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p q
variable {V : Type u} {I : Type w} {P : Type p} {Q : Type q}

def reindexEquivariantPoolFeeders (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation first) :
    EquivariantPoolHeaderGraph owner tailPermutation headPermutation second :=
  ⟨reindexPoolFeeders labels graph.val, graph.property.1, by
    intro pool head
    change graph.val.snd (labels.backward pool) head ↔
      graph.val.snd (labels.backward (second.forward pool)) (headPermutation.forward head)
    rw [conjugate_backward_commutes labels first second commutes pool]
    exact graph.property.2 _ _⟩

theorem reindex_equivariant_pool_feeders_roundtrip (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation first) :
    reindexEquivariantPoolFeeders owner tailPermutation headPermutation labels.symm second first
      (conjugate_backward_commutes labels first second commutes)
      (reindexEquivariantPoolFeeders owner tailPermutation headPermutation labels first second commutes graph) = graph :=
  Subtype.ext (reindex_pool_feeders_roundtrip labels graph.val)

def reindexEquivariantReachablePoolFeeders (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (graph : EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation first) :
    EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation second :=
  ⟨reindexEquivariantPoolFeeders owner tailPermutation headPermutation labels first second commutes graph.val,
    fun head => (reindex_pool_feeders_reached_iff labels graph.val.val head).mpr (graph.property head)⟩

def equivariantReachablePoolSourceLabels (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool)) :
    LabelIso (EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation first)
      (EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation second) where
  forward := reindexEquivariantReachablePoolFeeders owner tailPermutation headPermutation labels first second commutes
  backward := reindexEquivariantReachablePoolFeeders owner tailPermutation headPermutation labels.symm second first
    (conjugate_backward_commutes labels first second commutes)
  left_inverse := fun graph => Subtype.ext (Subtype.ext (reindex_pool_feeders_roundtrip labels graph.val.val))
  right_inverse := fun graph => Subtype.ext (Subtype.ext (reindex_pool_feeders_roundtrip labels.symm graph.val.val))

theorem equivariant_reachable_pool_header_count_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool)) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing source tails heads owner tailPermutation headPermutation first⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing target tails heads owner tailPermutation headPermutation second⟩ := by
  let iso := equivariantReachablePoolSourceLabels owner tailPermutation headPermutation labels first second commutes
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem equivariant_partition_reachable_core_number_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) :
    EquivariantPartitionReachableCoreNumber source first vertices partition =
      EquivariantPartitionReachableCoreNumber target second vertices partition :=
  equivariant_reachable_pool_header_count_pool_relabel source target vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) labels first second commutes

/-- Pool reindexing preserves the complete A inventory, not only its sum. -/
theorem equivariant_reachable_inventory_number_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (vertices : FiniteListing V) (permutation : LabelIso V V) (inventory : Nat → Nat) :
    EquivariantReachableInventoryNumber source first vertices permutation inventory =
      EquivariantReachableInventoryNumber target second vertices permutation inventory := by
  classical
  rw [equivariant_reachable_inventory_count_sum source first vertices permutation inventory,
    equivariant_reachable_inventory_count_sum target second vertices permutation inventory]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [equivariant_partition_reachable_core_number_pool_relabel source target labels first second commutes vertices partition]

end ReducibleFlow.Formal


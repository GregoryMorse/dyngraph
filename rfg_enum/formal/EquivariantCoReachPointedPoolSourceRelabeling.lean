module
public import EquivariantCoReachPointedInventoryRelabeling
public import EquivariantPoolSourceRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p q
variable {V : Type u} {I : Type w} {P : Type p} {Q : Type q}

def reindexEquivariantCoReachPointedPoolFeeders (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (exit : I) (graph : EquivariantCoReachPointedPoolHeaderGraph owner tail head first exit) :
    EquivariantCoReachPointedPoolHeaderGraph owner tail head second exit :=
  ⟨reindexEquivariantReachablePoolFeeders owner tail head labels first second commutes graph.val,
    fun head => graph.property head⟩

theorem reindex_equivariant_coreach_pointed_pool_roundtrip (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (exit : I) (graph : EquivariantCoReachPointedPoolHeaderGraph owner tail head first exit) :
    reindexEquivariantCoReachPointedPoolFeeders owner tail head labels.symm second first
      (conjugate_backward_commutes labels first second commutes) exit
      (reindexEquivariantCoReachPointedPoolFeeders owner tail head labels first second commutes exit graph) = graph :=
  Subtype.ext (Subtype.ext (Subtype.ext (reindex_pool_feeders_roundtrip labels graph.val.val.val)))

def equivariantCoReachPointedPoolSourceLabels (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool)) (exit : I) :
    LabelIso (EquivariantCoReachPointedPoolHeaderGraph owner tail head first exit)
      (EquivariantCoReachPointedPoolHeaderGraph owner tail head second exit) where
  forward := reindexEquivariantCoReachPointedPoolFeeders owner tail head labels first second commutes exit
  backward := reindexEquivariantCoReachPointedPoolFeeders owner tail head labels.symm second first
    (conjugate_backward_commutes labels first second commutes) exit
  left_inverse := reindex_equivariant_coreach_pointed_pool_roundtrip owner tail head labels first second commutes exit
  right_inverse := reindex_equivariant_coreach_pointed_pool_roundtrip owner tail head labels.symm second first
    (conjugate_backward_commutes labels first second commutes) exit

theorem equivariant_coreach_pointed_pool_count_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (labels : LabelIso P Q)
    (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool)) (exit : I) :
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing source tails heads owner tail head first exit⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing target tails heads owner tail head second exit⟩ := by
  let iso := equivariantCoReachPointedPoolSourceLabels owner tail head labels first second commutes exit
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem equivariant_partition_coreach_pointed_core_number_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (vertices : FiniteListing V) {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (exit : V) :
    EquivariantPartitionCoReachPointedCoreNumber source first vertices partition exit =
      EquivariantPartitionCoReachPointedCoreNumber target second vertices partition exit :=
  equivariant_coreach_pointed_pool_count_pool_relabel source target vertices (quotientListing vertices partition.val)
    (Quotient.mk partition.val) permutation (equivariantPartitionBlockPermutation partition) labels first second commutes
    (Quotient.mk partition.val exit)

theorem equivariant_coreach_pointed_inventory_number_pool_relabel (source : FiniteListing P) (target : FiniteListing Q)
    (labels : LabelIso P Q) (first : LabelIso P P) (second : LabelIso Q Q)
    (commutes : ∀ pool, labels.forward (first.forward pool) = second.forward (labels.forward pool))
    (vertices : FiniteListing V) (permutation : LabelIso V V) (exit : V) (inventory : Nat → Nat) :
    EquivariantCoReachPointedInventoryNumber source first vertices permutation exit inventory =
      EquivariantCoReachPointedInventoryNumber target second vertices permutation exit inventory := by
  classical
  rw [equivariant_coreach_pointed_inventory_decorated_partition_sum source first vertices permutation exit inventory,
    equivariant_coreach_pointed_inventory_decorated_partition_sum target second vertices permutation exit inventory]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  rw [equivariant_partition_coreach_pointed_core_number_pool_relabel source target labels first second commutes vertices partition exit]

end ReducibleFlow.Formal


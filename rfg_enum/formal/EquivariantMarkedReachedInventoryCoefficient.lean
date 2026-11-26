module
public import EquivariantSignedMarkedInventoryFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u} {P : Type p}

open Classical

noncomputable def equivariantInventoryMarkedReachedCoefficient (vertices : FiniteListing V)
    (permutation : LabelIso V V) (marked support : InvariantPredicate permutation)
    (inventory leftInventory rightInventory : Nat → Nat) : Int :=
  if support = allInvariantPredicate permutation then 0 else
    if addOrbitInventories leftInventory rightInventory = inventory then
      (2 ^ OrbitInventoryEdgeKernel
        (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex))
          (fun vertex => ¬ marked.val vertex.val)).elements.length
        (subtypeListing vertices support.val).elements.length
        (PermutationOrbitInventory
          (subtypeListing (subtypeListing vertices (fun vertex => ¬ support.val vertex)) (fun vertex => ¬ marked.val vertex.val))
          (invariantSubsetPermutation
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation support))
            (equivariantMarkedUnreachedTailPredicate permutation marked support))) leftInventory : Nat)
    else 0

/-- The interaction coefficient depends on the two complete inventories
and the unmarked unreached input cycles; neither marked tails nor signs are absorbed into it. -/
theorem equivariant_reduced_marked_inventory_coefficient (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (permutation : LabelIso V V)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat)
    (data : EquivariantFixedMarkedSplitSupport permutation marked) :
    equivariantReducedMarkedSupportWeight pools poolPermutation vertices permutation marked inventory data =
      equivariantSignedMarkedCoreWeight (subtypeListing vertices data.fst.val)
        (invariantSubsetPermutation permutation data.fst) (invariantPredicateRestriction permutation data.fst marked)
        (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition poolPermutation)
        (equivariantSaturatedReachableMarkedPoolGraphListing pools poolPermutation (subtypeListing vertices data.fst.val)) data.snd.fst *
      equivariantSignedMarkedCoreWeight (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation data.fst))
        (invariantPredicateRestriction permutation (complementInvariantPredicate permutation data.fst) marked)
        (fun partition => EquivariantSaturatedSinkHeaderGraph partition)
        (equivariantSaturatedSinkHeaderGraphListing (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex))) data.snd.snd *
      equivariantInventoryMarkedReachedCoefficient vertices permutation marked data.fst inventory
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd.val) := by
  unfold equivariantReducedMarkedSupportWeight equivariantInventoryMarkedReachedCoefficient
  rw [equivariant_partition_marked_reached_cross_inventory_kernel]
  by_cases full : data.fst = allInvariantPredicate permutation
  · simp only [if_pos full, Int.mul_zero]
  · simp only [if_neg full]
    by_cases same : addOrbitInventories
        (PartitionBlockOrbitInventory (subtypeListing vertices data.fst.val) data.snd.fst.val)
        (PartitionBlockOrbitInventory (subtypeListing vertices (fun vertex => ¬ data.fst.val vertex)) data.snd.snd.val) = inventory
    · simp only [if_pos same]
      rfl
    · simp only [if_neg same, Int.mul_zero]

end ReducibleFlow.Formal


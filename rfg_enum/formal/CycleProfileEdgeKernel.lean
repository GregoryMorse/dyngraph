module
public import CyclePairEdgeOrbits
public import InvariantSigmaPredicates
public import WeightedRowCapacities

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {J : Type w}

abbrev CycleProfileEdgeFiber (leftSizes : I → Nat) (rightSizes : J → Nat) (pair : I × J) :=
  Fin (leftSizes pair.fst) × Fin (rightSizes pair.snd)

def cycleProfileEdgeLabels (leftSizes : I → Nat) (rightSizes : J → Nat) :
    LabelIso (CyclicAtlasVertex leftSizes × CyclicAtlasVertex rightSizes)
      (Sigma (CycleProfileEdgeFiber leftSizes rightSizes)) where
  forward := fun v => ⟨(v.fst.fst, v.snd.fst), (v.fst.snd, v.snd.snd)⟩
  backward := fun v => (⟨v.fst.fst, v.snd.fst⟩, ⟨v.fst.snd, v.snd.snd⟩)
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

def cycleProfileEdgePermutation (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ j, 0 < rightSizes j) :
    LabelIso (CyclicAtlasVertex leftSizes × CyclicAtlasVertex rightSizes)
      (CyclicAtlasVertex leftSizes × CyclicAtlasVertex rightSizes) :=
  (cyclicAtlasPermutation leftSizes leftPositive).product (cyclicAtlasPermutation rightSizes rightPositive)

def cycleProfileEdgeFiberPermutation (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ j, 0 < rightSizes j) (pair : I × J) :
    LabelIso (CycleProfileEdgeFiber leftSizes rightSizes pair) (CycleProfileEdgeFiber leftSizes rightSizes pair) :=
  cyclePairPermutation (leftSizes pair.fst) (leftPositive pair.fst) (rightSizes pair.snd) (rightPositive pair.snd)

theorem cycle_profile_edge_labels_commute (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ j, 0 < rightSizes j)
    (v : CyclicAtlasVertex leftSizes × CyclicAtlasVertex rightSizes) :
    (cycleProfileEdgeLabels leftSizes rightSizes).forward
      ((cycleProfileEdgePermutation leftSizes leftPositive rightSizes rightPositive).forward v) =
        (sigmaPermutation (cycleProfileEdgeFiberPermutation leftSizes leftPositive rightSizes rightPositive)).forward
          ((cycleProfileEdgeLabels leftSizes rightSizes).forward v) := rfl

/-- The actual double gcd sum over concrete cycles, including repeated
lengths. Changing a profile listing only changes its summation order. -/
def CycleEdgeKernel (left : FiniteListing I) (right : FiniteListing J)
    (leftSizes : I → Nat) (rightSizes : J → Nat) : Nat :=
  ((productListing left right).elements.map (fun pair => Nat.gcd (leftSizes pair.fst) (rightSizes pair.snd))).sum

theorem cycle_profile_invariant_edge_count (left : FiniteListing I) (right : FiniteListing J)
    (leftSizes : I → Nat) (leftPositive : ∀ i, 0 < leftSizes i)
    (rightSizes : J → Nat) (rightPositive : ∀ j, 0 < rightSizes j) :
    finiteCardinality ⟨invariantPredicateListing
      (productListing (sigmaListing left (fun i => finListing (leftSizes i)))
        (sigmaListing right (fun j => finListing (rightSizes j))))
      (cycleProfileEdgePermutation leftSizes leftPositive rightSizes rightPositive)⟩ =
        2 ^ CycleEdgeKernel left right leftSizes rightSizes := by
  let fibers := fun pair : I × J => productListing (finListing (leftSizes pair.fst)) (finListing (rightSizes pair.snd))
  let permutations := cycleProfileEdgeFiberPermutation leftSizes leftPositive rightSizes rightPositive
  have relabeled := invariant_predicate_count_relabel (cycleProfileEdgeLabels leftSizes rightSizes)
    (productListing (sigmaListing left (fun i => finListing (leftSizes i)))
      (sigmaListing right (fun j => finListing (rightSizes j))))
    (sigmaListing (productListing left right) fibers)
    (cycleProfileEdgePermutation leftSizes leftPositive rightSizes rightPositive) (sigmaPermutation permutations)
    (cycle_profile_edge_labels_commute leftSizes leftPositive rightSizes rightPositive)
  have grouped := invariant_sigma_predicate_count (productListing left right) fibers permutations
  have localCounts : ∀ pair : I × J, finiteCardinality ⟨invariantPredicateListing (fibers pair) (permutations pair)⟩ =
      2 ^ Nat.gcd (leftSizes pair.fst) (rightSizes pair.snd) :=
    fun pair => cycle_pair_invariant_edge_count _ (leftPositive pair.fst) _ (rightPositive pair.snd)
  exact relabeled.trans (grouped.trans ((congrArg List.prod (List.map_congr_left (fun pair _ => localCounts pair))).trans
    (product_power_two _ _)))

end ReducibleFlow.Formal


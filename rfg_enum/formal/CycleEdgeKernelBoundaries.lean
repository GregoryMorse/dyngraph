module
public import InvariantBipartiteEdges

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {I : Type u} {J : Type w}

theorem cycle_edge_kernel_empty_left (left : FiniteListing I) (right : FiniteListing J)
    (leftSizes : I → Nat) (rightSizes : J → Nat) (empty : left.elements = []) :
    CycleEdgeKernel left right leftSizes rightSizes = 0 := by
  simp [CycleEdgeKernel, productListing, listProduct, empty]

theorem cycle_edge_kernel_empty_right (left : FiniteListing I) (right : FiniteListing J)
    (leftSizes : I → Nat) (rightSizes : J → Nat) (empty : right.elements = []) :
    CycleEdgeKernel left right leftSizes rightSizes = 0 := by
  have noPairs : left.elements.flatMap (fun _ => ([] : List (I × J))) = [] := by
    induction left.elements with
    | nil => rfl
    | cons a xs ih => simpa only [List.flatMap_cons, List.nil_append] using ih
  simp only [CycleEdgeKernel, productListing, listProduct, empty, List.map_nil]
  rw [noPairs]
  rfl

theorem cycle_edge_kernel_fixed_target (left : FiniteListing I) (leftSizes : I → Nat) :
    CycleEdgeKernel left (finListing 1) leftSizes (fun _ => 1) = left.elements.length := by
  have simplify : ((productListing left (finListing 1)).elements.map
      (fun pair => Nat.gcd (leftSizes pair.fst) (1 : Nat))).sum =
        (productListing left (finListing 1)).elements.length * 1 :=
    (congrArg List.sum (List.map_congr_left (fun pair _ => Nat.gcd_one_right (leftSizes pair.fst)))).trans (sum_map_constant _ 1)
  change _ = left.elements.length
  rw [show CycleEdgeKernel left (finListing 1) leftSizes (fun _ => 1) = _ from simplify]
  change (listProduct left.elements (finListing 1).elements).length * 1 = _
  rw [listProduct_length, fin_listing_length, Nat.mul_one, Nat.mul_one]

theorem cycle_pair_invariant_edge_fixed_target (p : Nat) (positive : 0 < p) :
    finiteCardinality ⟨invariantPredicateListing (productListing (finListing p) (finListing 1))
      (cyclePairPermutation p positive 1 (by decide))⟩ = 2 := by
  rw [cycle_pair_invariant_edge_count, Nat.gcd_one_right, Nat.pow_one]

theorem cycle_profile_invariant_edge_fixed_target (left : FiniteListing I)
    (leftSizes : I → Nat) (leftPositive : ∀ k, 0 < leftSizes k) :
    finiteCardinality ⟨invariantPredicateListing
      (productListing (sigmaListing left (fun k => finListing (leftSizes k)))
        (sigmaListing (finListing 1) (fun _ => finListing 1)))
      (cycleProfileEdgePermutation leftSizes leftPositive (fun _ => 1) (fun _ => by decide))⟩ =
        2 ^ left.elements.length := by
  rw [cycle_profile_invariant_edge_count, cycle_edge_kernel_fixed_target]

end ReducibleFlow.Formal


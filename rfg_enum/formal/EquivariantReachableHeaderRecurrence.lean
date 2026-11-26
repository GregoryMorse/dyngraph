module
public import EquivariantSelectedReachableFactors
public import WeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p a c d
variable {V : Type u} {I : Type w} {P : Type p} {A : Type a} {C : Type c} {D : Type d}

theorem finite_listing_sum_remove_point (listing : FiniteListing A) (point : A) (weight : A → Nat) :
    (listing.elements.map weight).sum = weight point +
      ((subtypeListing listing (fun x => x ≠ point)).elements.map (fun x => weight x.val)).sum := by
  classical
  have split : (listing.elements.map weight).sum =
      (listing.elements.map (fun x => (if x = point then weight point else 0) + (if x ≠ point then weight x else 0))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    by_cases same : x = point
    · subst x
      rw [if_pos rfl, if_neg (show ¬ point ≠ point from fun different => different rfl), Nat.add_zero]
    · rw [if_neg same, if_pos same, Nat.zero_add]
  rw [sum_map_add_weights, sum_map_single_weight listing.nodup point (listing.complete point)] at split
  exact split.trans (congrArg (fun number => weight point + number) (weighted_subtype_sum listing (fun x => x ≠ point) weight).symm)

noncomputable def equivariantProperReachedFactorSum (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) : Nat :=
  ((subtypeListing (invariantPredicateListing heads headPermutation)
    (fun selected => selected ≠ allInvariantPredicate headPermutation)).elements.map (fun selected =>
      equivariantSelectedReachableFactor pools tails heads owner tailPermutation headPermutation poolPermutation commutes selected.val)).sum

theorem equivariant_pool_header_full_proper_split (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ +
        equivariantProperReachedFactorSum pools tails heads owner tailPermutation headPermutation poolPermutation commutes := by
  rw [equivariant_pool_reachable_factor_sum,
    finite_listing_sum_remove_point (invariantPredicateListing heads headPermutation) (allInvariantPredicate headPermutation),
    equivariant_full_reached_factor_count]
  rfl

/-- Isolating the full reached support proves the subtraction recurrence;
no reachability hypothesis or nonempty-support assumption is added. -/
theorem equivariant_reachable_header_recurrence (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    (finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ : Int) =
      (finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ : Int) *
        (finiteCardinality ⟨invariantPredicateListing (productListing pools heads) (poolPermutation.product headPermutation)⟩ : Int) -
        (equivariantProperReachedFactorSum pools tails heads owner tailPermutation headPermutation poolPermutation commutes : Int) := by
  have counted := equivariant_pool_header_full_proper_split pools tails heads owner tailPermutation headPermutation poolPermutation commutes
  rw [equivariant_pool_header_graph_count pools tails heads owner tailPermutation headPermutation poolPermutation] at counted
  have integer := congrArg (fun n : Nat => (n : Int)) counted
  rw [Int.natCast_add, Int.natCast_mul] at integer
  omega

theorem equivariant_reachable_header_cycle_recurrence (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (poolCycles : FiniteListing C) (headCycles : FiniteListing D)
    (poolSizes : C → Nat) (poolPositive : ∀ c, 0 < poolSizes c) (headSizes : D → Nat) (headPositive : ∀ d, 0 < headSizes d)
    (poolAtlas : PermutationCycleAtlas poolPermutation poolSizes poolPositive)
    (headAtlas : PermutationCycleAtlas headPermutation headSizes headPositive) :
    (finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ : Int) =
      (finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ : Int) *
        (2 ^ CycleEdgeKernel poolCycles headCycles poolSizes headSizes : Nat) -
        (equivariantProperReachedFactorSum pools tails heads owner tailPermutation headPermutation poolPermutation commutes : Int) := by
  have counted := equivariant_pool_header_full_proper_split pools tails heads owner tailPermutation headPermutation poolPermutation commutes
  rw [equivariant_pool_header_cycle_kernel pools tails heads owner tailPermutation headPermutation poolPermutation
    poolCycles headCycles poolSizes poolPositive headSizes headPositive poolAtlas headAtlas] at counted
  have integer := congrArg (fun n : Nat => (n : Int)) counted
  rw [Int.natCast_add, Int.natCast_mul] at integer
  omega

end ReducibleFlow.Formal


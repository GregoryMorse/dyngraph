module
public import FinitePermutationCycleAtlas
public import InvariantBipartiteEdges
public import PermutationOrbitInventories
public import FinitePrefixSum

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {V : Type u} {W : Type w}

open Classical

noncomputable def finiteLengthHistogram (labels : List A) (tag : A → Nat) : Nat → Nat :=
  fun length => (labels.map (fun a => if tag a = length then 1 else 0)).sum

theorem bounded_length_histogram_sum (listing : FiniteListing A) (tag : A → Nat)
    (bound : Nat) (bounded : ∀ a, tag a ≤ bound) (weight : Nat → Nat) :
    (listing.elements.map (fun a => weight (tag a))).sum =
      NatPrefixSum (bound + 1) (fun length => finiteLengthHistogram listing.elements tag length * weight length) := by
  let finiteTag : A → Fin (bound + 1) := fun a => ⟨tag a, by have limit := bounded a; omega⟩
  have grouped := finite_weighted_grouping listing.elements (finListing (bound + 1)) finiteTag (fun i => weight i.val)
  have counts : ∀ i : Fin (bound + 1),
      (listing.elements.filter (fun a => decide (finiteTag a = i))).length =
      finiteLengthHistogram listing.elements tag i.val := by
    intro i
    have sameFilter : listing.elements.filter (fun a => decide (finiteTag a = i)) =
        listing.elements.filter (fun a => decide (tag a = i.val)) := by
      apply List.filter_congr
      intro a _
      by_cases same : tag a = i.val
      · have equal : finiteTag a = i := Fin.ext same
        simp only [equal, same, decide_true]
      · have unequal : finiteTag a ≠ i := fun equal => same (congrArg Fin.val equal)
        simp only [unequal, same, decide_false]
    rw [sameFilter]
    have counted := sum_map_indicator_filter listing.elements tag i.val 1
    rw [Nat.mul_one] at counted
    exact counted.symm
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun i _ => congrArg (· * weight i.val) (counts i))))

theorem permutation_orbit_inventory_weight_sum (vertices : FiniteListing V) (permutation : LabelIso V V)
    (bound : Nat) (bounded : ∀ orbit, PermutationOrbitLength vertices permutation orbit ≤ bound) (weight : Nat → Nat) :
    ((permutationOrbitListing vertices permutation).elements.map
      (fun orbit => weight (PermutationOrbitLength vertices permutation orbit))).sum =
    NatPrefixSum (bound + 1) (fun length => PermutationOrbitInventory vertices permutation length * weight length) :=
  bounded_length_histogram_sum (permutationOrbitListing vertices permutation)
    (PermutationOrbitLength vertices permutation) bound bounded weight

theorem permutation_orbit_inventory_total (vertices : FiniteListing V) (permutation : LabelIso V V)
    (bound : Nat) (bounded : ∀ orbit, PermutationOrbitLength vertices permutation orbit ≤ bound) :
    (permutationOrbitListing vertices permutation).elements.length =
      NatPrefixSum (bound + 1) (PermutationOrbitInventory vertices permutation) := by
  have counted := permutation_orbit_inventory_weight_sum vertices permutation bound bounded (fun _ => 1)
  rw [sum_map_constant, Nat.mul_one] at counted
  simpa only [Nat.mul_one] using counted

noncomputable def PermutationOrbitCrossKernel (left : FiniteListing V) (right : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) : Nat :=
  CycleEdgeKernel (permutationOrbitListing left first) (permutationOrbitListing right second)
    (PermutationOrbitLength left first) (PermutationOrbitLength right second)

/-- The free-edge kernel holds for every finite pair of permutations;
no cycle-atlas existence assumption is left to the caller. -/
theorem finite_invariant_cross_edge_kernel (left : FiniteListing V) (right : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) :
    finiteCardinality ⟨invariantPredicateListing (productListing left right) (first.product second)⟩ =
      2 ^ PermutationOrbitCrossKernel left right first second := by
  have counted := invariant_bipartite_edge_cycle_kernel left right first second
    (permutationOrbitListing left first) (permutationOrbitListing right second)
    (finiteOrbitPeriod left first) (finite_orbit_period_positive left first)
    (finiteOrbitPeriod right second) (finite_orbit_period_positive right second)
    (finitePermutationCycleAtlas left first) (finitePermutationCycleAtlas right second)
  have leftSizes : finiteOrbitPeriod left first = PermutationOrbitLength left first :=
    funext (fun orbit => (finite_orbit_length_eq_period left first orbit).symm)
  have rightSizes : finiteOrbitPeriod right second = PermutationOrbitLength right second :=
    funext (fun orbit => (finite_orbit_length_eq_period right second orbit).symm)
  rw [leftSizes, rightSizes] at counted
  exact (invariant_bipartite_edge_predicate_count left right first second).symm.trans counted

def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))

/-- Both repetitions of a cycle length contribute their multiplicity;
the exact gcd kernel is therefore a function of the two inventories. -/
theorem permutation_cross_kernel_inventory (left : FiniteListing V) (right : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (leftBound rightBound : Nat)
    (leftBounded : ∀ orbit, PermutationOrbitLength left first orbit ≤ leftBound)
    (rightBounded : ∀ orbit, PermutationOrbitLength right second orbit ≤ rightBound) :
    PermutationOrbitCrossKernel left right first second =
      OrbitInventoryEdgeKernel leftBound rightBound (PermutationOrbitInventory left first) (PermutationOrbitInventory right second) := by
  have rows := weighted_product_sum (permutationOrbitListing left first) (permutationOrbitListing right second)
    (fun pair => Nat.gcd (PermutationOrbitLength left first pair.fst) (PermutationOrbitLength right second pair.snd))
  have inner : ∀ orbit : PermutationOrbit first,
      ((permutationOrbitListing right second).elements.map
        (fun other => Nat.gcd (PermutationOrbitLength left first orbit) (PermutationOrbitLength right second other))).sum =
      NatPrefixSum (rightBound + 1) (fun other =>
        PermutationOrbitInventory right second other * Nat.gcd (PermutationOrbitLength left first orbit) other) :=
    fun orbit => permutation_orbit_inventory_weight_sum right second rightBound rightBounded
      (fun other => Nat.gcd (PermutationOrbitLength left first orbit) other)
  refine rows.trans ((congrArg List.sum (List.map_congr_left (fun orbit _ => inner orbit))).trans ?_)
  have outer := permutation_orbit_inventory_weight_sum left first leftBound leftBounded
    (fun length => NatPrefixSum (rightBound + 1) (fun other =>
      PermutationOrbitInventory right second other * Nat.gcd length other))
  refine outer.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro length _
  exact (sum_map_mul_left_nat (finListing (rightBound + 1)).elements
    (PermutationOrbitInventory left first length.val)
    (fun other => PermutationOrbitInventory right second other.val * Nat.gcd length.val other.val)).symm

theorem finite_invariant_cross_edge_inventory_kernel (left : FiniteListing V) (right : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (leftBound rightBound : Nat)
    (leftBounded : ∀ orbit, PermutationOrbitLength left first orbit ≤ leftBound)
    (rightBounded : ∀ orbit, PermutationOrbitLength right second orbit ≤ rightBound) :
    finiteCardinality ⟨invariantPredicateListing (productListing left right) (first.product second)⟩ =
      2 ^ OrbitInventoryEdgeKernel leftBound rightBound
        (PermutationOrbitInventory left first) (PermutationOrbitInventory right second) :=
  (finite_invariant_cross_edge_kernel left right first second).trans
    (congrArg (fun exponent => 2 ^ exponent)
      (permutation_cross_kernel_inventory left right first second leftBound rightBound leftBounded rightBounded))

end ReducibleFlow.Formal


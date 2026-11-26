module
public import EquivariantCoReachPointedPoolGraphs
public import EquivariantReachedPartitionMarks

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {I : Type v} {P : Type p}

open Classical

def equivariantFullCoReachPointedPoolLabels (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    LabelIso (EquivariantExactCoReachPointedPoolHeaderGraph owner tail head pool exit (allInvariantPredicate head))
      (EquivariantCoReachPointedPoolHeaderGraph owner tail head pool exit) where
  forward graph := ⟨graph.val, fun i => (graph.property i).mpr True.intro⟩
  backward graph := ⟨graph.val, fun i => ⟨fun _ => True.intro, fun _ => graph.property i⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem equivariant_full_pointed_coreached_header_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit
      (allInvariantPredicate head)⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ := by
  let labels := equivariantFullCoReachPointedPoolLabels owner tail head pool exit
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

abbrev EquivariantProperCoReachPointedPoolGraph (owner : V → I) (tail : LabelIso V V)
    (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :=
  Sigma (fun required : {required : InvariantPredicate head // required ≠ allInvariantPredicate head} =>
    EquivariantExactCoReachPointedPoolHeaderGraph owner tail head pool exit required.val)

noncomputable def equivariantProperCoReachPointedPoolGraphListing (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    FiniteListing (EquivariantProperCoReachPointedPoolGraph owner tail head pool exit) :=
  sigmaListing (subtypeListing (invariantPredicateListing heads head)
    (fun required => required ≠ allInvariantPredicate head))
    (fun required => equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required.val)

theorem equivariant_pointed_pool_full_proper_count (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tail head pool⟩ =
      finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ +
        finiteCardinality ⟨equivariantProperCoReachPointedPoolGraphListing pools tails heads owner tail head pool exit⟩ := by
  have decomposed := equivariant_pointed_pool_exact_coreached_sum pools tails heads owner tail head pool commutes exit fixed
  rw [finite_listing_sum_remove_point (invariantPredicateListing heads head) (allInvariantPredicate head),
    equivariant_full_pointed_coreached_header_count pools tails heads owner tail head pool exit] at decomposed
  let supports := subtypeListing (invariantPredicateListing heads head)
    (fun required => required ≠ allInvariantPredicate head)
  have proper := cardinality_sigma supports
    (fun required => ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required.val⟩)
    ⟨equivariantProperCoReachPointedPoolGraphListing pools tails heads owner tail head pool exit⟩
  exact decomposed.trans (congrArg (fun count =>
    finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ + count) proper.symm)

theorem equivariant_pointed_pool_full_proper_subtraction (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P)
    (commutes : ∀ v, owner (tail.forward v) = head.forward (owner v))
    (exit : I) (fixed : head.forward exit = exit) :
    (finiteCardinality ⟨equivariantCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit⟩ : Int) =
      (finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tail head pool⟩ : Int) -
        (finiteCardinality ⟨equivariantProperCoReachPointedPoolGraphListing pools tails heads owner tail head pool exit⟩ : Int) := by
  have counted := congrArg (fun n : Nat => (n : Int))
    (equivariant_pointed_pool_full_proper_count pools tails heads owner tail head pool commutes exit fixed)
  rw [Int.natCast_add] at counted
  omega

/-- The distinguished exit is forced into every contributing support.
The zero mask is justified by the actual missing-exit graph population. -/
theorem equivariant_proper_pointed_pool_support_sum (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tail : LabelIso V V) (head : LabelIso I I) (pool : LabelIso P P) (exit : I) :
    (finiteCardinality ⟨equivariantProperCoReachPointedPoolGraphListing pools tails heads owner tail head pool exit⟩ : Int) =
      ((invariantPredicateListing heads head).elements.map (fun required =>
        if required = allInvariantPredicate head then 0 else
          if required.val exit then
            (finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner
              tail head pool exit required⟩ : Int) else 0)).sum := by
  let supports := subtypeListing (invariantPredicateListing heads head)
    (fun required => required ≠ allInvariantPredicate head)
  let weight := fun required : InvariantPredicate head =>
    (finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required⟩ : Int)
  have counted := congrArg (fun n : Nat => (n : Int))
    (cardinality_sigma supports
      (fun required => ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required.val⟩)
      ⟨equivariantProperCoReachPointedPoolGraphListing pools tails heads owner tail head pool exit⟩)
  have cast := nat_inventory_sum_int_cast supports.elements (fun required =>
    finiteCardinality ⟨equivariantExactCoReachPointedPoolHeaderGraphListing pools tails heads owner tail head pool exit required.val⟩)
  have masked := weighted_subtype_sum_integer (invariantPredicateListing heads head)
    (fun required => required ≠ allInvariantPredicate head) weight
  refine counted.trans (cast.trans (masked.trans (congrArg List.sum (List.map_congr_left ?_))))
  intro required _
  by_cases full : required = allInvariantPredicate head
  · simp only [full, ne_eq, not_true_eq_false, if_false, if_true]
  · simp only [full, ne_eq, not_false_eq_true, if_false, if_true]
    by_cases inside : required.val exit
    · simp only [if_pos inside, weight]
    · rw [if_neg inside]
      exact congrArg (fun n : Nat => (n : Int))
        (equivariant_exact_pointed_pool_missing_exit_zero pools tails heads owner tail head pool exit required inside)

end ReducibleFlow.Formal


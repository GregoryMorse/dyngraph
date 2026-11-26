module
public import EquivariantReachableLayerKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p c d
variable {V : Type u} {I : Type w} {P : Type p} {C : Type c} {D : Type d}

abbrev EquivariantPoolReachableSplit (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :=
  Sigma (fun selected : InvariantPredicate headPermutation =>
    EquivariantExactPoolHeaderGraph owner tailPermutation headPermutation poolPermutation selected.val)

noncomputable def equivariantPoolReachableSplitListing (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    FiniteListing (EquivariantPoolReachableSplit owner tailPermutation headPermutation poolPermutation) :=
  sigmaListing (invariantPredicateListing heads headPermutation) (fun selected =>
    equivariantExactPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation selected.val)

def equivariantPoolReachableSplitLabels (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    LabelIso (EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation)
      (EquivariantPoolReachableSplit owner tailPermutation headPermutation poolPermutation) where
  forward graph := ⟨equivariantPoolReachedPredicate owner tailPermutation headPermutation poolPermutation commutes graph,
    ⟨graph, fun _ => Iff.rfl⟩⟩
  backward data := data.snd.val
  left_inverse _ := rfl
  right_inverse data := by
    apply sigma_subtype_components_ext
      (fun (selected : InvariantPredicate headPermutation)
        (graph : EquivariantPoolHeaderGraph owner tailPermutation headPermutation poolPermutation) =>
        ∀ head : I, PoolHeaderReached graph.val head ↔ selected.val head)
    · apply Subtype.ext
      funext head
      exact propext (data.snd.property head)
    · rfl

/-- Every invariant pooled graph has exactly one reached support.
The sum includes the empty and full supports without exceptions. -/
theorem equivariant_pool_header_reachable_set_sum (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v)) :
    finiteCardinality ⟨equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ =
      ((invariantPredicateListing heads headPermutation).elements.map (fun selected =>
        finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools tails heads owner
          tailPermutation headPermutation poolPermutation selected.val⟩)).sum := by
  let labels := equivariantPoolReachableSplitLabels owner tailPermutation headPermutation poolPermutation commutes
  let listing := equivariantPoolReachableSplitListing pools tails heads owner tailPermutation headPermutation poolPermutation
  have counted := cardinality_bijection
    ⟨equivariantPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩
    ⟨listing⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (cardinality_sigma (invariantPredicateListing heads headPermutation)
    (fun selected => ⟨equivariantExactPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation selected.val⟩)
    ⟨listing⟩)

theorem equivariant_pool_header_reachable_cycle_sum (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (poolCycles : FiniteListing C) (headCycles : FiniteListing D)
    (poolSizes : C → Nat) (poolPositive : ∀ c, 0 < poolSizes c) (headSizes : D → Nat) (headPositive : ∀ d, 0 < headSizes d)
    (poolAtlas : PermutationCycleAtlas poolPermutation poolSizes poolPositive)
    (headAtlas : PermutationCycleAtlas headPermutation headSizes headPositive) :
    finiteCardinality ⟨equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation⟩ *
        2 ^ CycleEdgeKernel poolCycles headCycles poolSizes headSizes =
      ((invariantPredicateListing heads headPermutation).elements.map (fun selected =>
        finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools tails heads owner
          tailPermutation headPermutation poolPermutation selected.val⟩)).sum :=
  (equivariant_pool_header_cycle_kernel pools tails heads owner tailPermutation headPermutation poolPermutation
    poolCycles headCycles poolSizes poolPositive headSizes headPositive poolAtlas headAtlas).symm.trans
    (equivariant_pool_header_reachable_set_sum pools tails heads owner tailPermutation headPermutation poolPermutation commutes)

def allInvariantPredicate (permutation : LabelIso I I) : InvariantPredicate permutation := ⟨fun _ => True, fun _ => Iff.rfl⟩

def equivariantFullReachedLabels (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    LabelIso (EquivariantExactPoolHeaderGraph owner tailPermutation headPermutation poolPermutation
      (allInvariantPredicate headPermutation).val)
      (EquivariantReachablePoolHeaderGraph owner tailPermutation headPermutation poolPermutation) where
  forward graph := ⟨graph.val, fun head => (graph.property head).mpr True.intro⟩
  backward graph := ⟨graph.val, fun head => ⟨fun _ => True.intro, fun _ => graph.property head⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem equivariant_full_reached_header_count (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P) :
    finiteCardinality ⟨equivariantExactPoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation
      (allInvariantPredicate headPermutation).val⟩ =
      finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ :=
  let labels := equivariantFullReachedLabels owner tailPermutation headPermutation poolPermutation
  cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_reachable_header_no_pools (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (noPools : ∀ _pool : P, False) (nonempty : Nonempty I) :
    finiteCardinality ⟨equivariantReachablePoolHeaderGraphListing pools tails heads owner tailPermutation headPermutation poolPermutation⟩ = 0 := by
  apply cardinality_empty
  intro graph
  obtain ⟨head⟩ := nonempty
  obtain ⟨pool, _, _, _⟩ := graph.property head
  exact noPools pool

end ReducibleFlow.Formal


module
public import EquivariantSelectedMarkedReachableFactors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w p
variable {V : Type u} {I : Type w} {P : Type p}

def invariantPredicateRestriction (permutation : LabelIso V V)
    (support predicate : InvariantPredicate permutation) :
    InvariantPredicate (invariantSubsetPermutation permutation support) :=
  ⟨fun vertex => predicate.val vertex.val, fun vertex => predicate.property vertex.val⟩

theorem complement_header_owner_permutation_commutes (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) (v : {v // ¬ selected.val (owner v)}) :
    complementHeaderOwner owner selected.val
      ((invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))).forward v) =
      (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)).forward
        (complementHeaderOwner owner selected.val v) :=
  Subtype.ext (commutes v.val)

noncomputable def equivariantSelectedMarkedCrossKernel
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (marked selected : InvariantPredicate headPermutation) : Nat :=
  let rightTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
    (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
  let rightHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  let leftHead := invariantSubsetPermutation headPermutation selected
  let rightMarked := invariantPredicateRestriction headPermutation (complementInvariantPredicate headPermutation selected) marked
  let rightOwner := complementHeaderOwner owner selected.val
  let rightCommutes := complement_header_owner_permutation_commutes owner tailPermutation headPermutation commutes selected
  PermutationOrbitCrossKernel
    (subtypeListing (subtypeListing tails (fun v => ¬ selected.val (owner v)))
      (fun v => ¬ marked.val (owner v.val)))
    (subtypeListing heads selected.val)
    (invariantSubsetPermutation rightTail (complementInvariantPredicate rightTail
      (ownerPullbackInvariantPredicate rightOwner rightTail rightHead rightCommutes rightMarked))) leftHead

/-- The kernel has only unmarked, unreached tails. Marked unreached
vertices do not create an additional family of free edges. -/
theorem equivariant_selected_marked_cross_cycle_kernel
    (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (marked selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantRestrictedSinkCrossListing
      (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads selected.val)
      (complementHeaderOwner owner selected.val) (fun i => marked.val i.val)
      (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
      (invariantSubsetPermutation headPermutation selected)⟩ =
      2 ^ equivariantSelectedMarkedCrossKernel tails heads owner tailPermutation headPermutation commutes marked selected :=
  equivariant_restricted_sink_cross_cycle_kernel
    (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads selected.val)
    (complementHeaderOwner owner selected.val)
    (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
      (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
    (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected))
    (invariantSubsetPermutation headPermutation selected)
    (complement_header_owner_permutation_commutes owner tailPermutation headPermutation commutes selected)
    (invariantPredicateRestriction headPermutation (complementInvariantPredicate headPermutation selected) marked)

theorem equivariant_selected_marked_reachable_kernel_count
    (pools : FiniteListing P) (tails : FiniteListing V) (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I) (poolPermutation : LabelIso P P)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (marked selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantExactMarkedPoolHeaderGraphListing pools tails heads owner marked.val
      tailPermutation headPermutation poolPermutation selected.val⟩ =
      finiteCardinality ⟨equivariantReachableMarkedPoolHeaderGraphListing pools
        (subtypeListing tails (fun v => selected.val (owner v))) (subtypeListing heads selected.val)
        (selectedHeaderOwner owner selected.val) (fun i => marked.val i.val)
        (invariantSubsetPermutation tailPermutation (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
        (invariantSubsetPermutation headPermutation selected) poolPermutation⟩ *
      finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing
        (subtypeListing tails (fun v => ¬ selected.val (owner v))) (subtypeListing heads (fun i => ¬ selected.val i))
        (complementHeaderOwner owner selected.val) (fun i => marked.val i.val)
        (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
          (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
        (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected))⟩ *
      2 ^ equivariantSelectedMarkedCrossKernel tails heads owner tailPermutation headPermutation commutes marked selected := by
  have counted := equivariant_selected_marked_reachable_factor_count pools tails heads owner marked.val
    tailPermutation headPermutation poolPermutation commutes selected
  unfold equivariantSelectedMarkedReachableFactor at counted
  exact counted.trans (congrArg (fun cross => _ * cross)
    (equivariant_selected_marked_cross_cycle_kernel tails heads owner tailPermutation headPermutation commutes marked selected))

end ReducibleFlow.Formal


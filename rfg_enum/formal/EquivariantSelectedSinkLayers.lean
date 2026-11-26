module
public import EquivariantHeaderSinkLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v w z
variable {V : Type u} {I : Type v}

noncomputable def unmarkedFirstPredicateLabels (selected : V → Prop) :
    LabelIso V (Sum {v // ¬ selected v} {v // selected v}) :=
  (predicateLabelIso selected).trans (sumSwapLabels _ _)

theorem unmarked_first_predicate_labels_commutes
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) (v : V) :
    (unmarkedFirstPredicateLabels selected.val).forward (permutation.forward v) =
      ((invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)).sum
        (invariantSubsetPermutation permutation selected)).forward
          ((unmarkedFirstPredicateLabels selected.val).forward v) := by
  have split := invariant_subset_split_commutes permutation selected v
  change (sumSwapLabels _ _).forward ((predicateLabelIso selected.val).forward (permutation.forward v)) =
    ((invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)).sum
      (invariantSubsetPermutation permutation selected)).forward
        ((sumSwapLabels _ _).forward ((predicateLabelIso selected.val).forward v))
  rw [split]
  cases (predicateLabelIso selected.val).forward v <;> rfl

theorem unmarked_first_header_owner_commutes (owner : V → I) (selected : I → Prop) (v : V) :
    (unmarkedFirstPredicateLabels selected).forward (owner v) =
      Sum.map (complementHeaderOwner owner selected) (selectedHeaderOwner owner selected)
        ((unmarkedFirstPredicateLabels (fun v => selected (owner v))).forward v) := by
  have split := selected_header_owner_split_commutes owner selected v
  change (sumSwapLabels _ _).forward ((predicateLabelIso selected).forward (owner v)) =
    Sum.map (complementHeaderOwner owner selected) (selectedHeaderOwner owner selected)
      ((sumSwapLabels _ _).forward ((predicateLabelIso (fun v => selected (owner v))).forward v))
  rw [split]
  cases (predicateLabelIso (fun v => selected (owner v))).forward v <;> rfl

theorem unmarked_first_right_sink_required_iff (selected : I → Prop) (i : I) :
    rightSinkRequired ((unmarkedFirstPredicateLabels selected).forward i) ↔ selected i := by
  classical
  change rightSinkRequired ((sumSwapLabels _ _).forward (predicateSplit selected i)) ↔ selected i
  unfold predicateSplit
  by_cases member : selected i
  · rw [dif_pos member]
    exact ⟨fun _ => member, fun _ => True.intro⟩
  · rw [dif_neg member]
    exact ⟨False.elim, fun impossible => member impossible⟩

noncomputable def equivariantSelectedSinkFactor (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) : Nat :=
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let remainingTails := subtypeListing tails (fun v => ¬ selected.val (owner v))
  let remainingHeads := subtypeListing heads (fun i => ¬ selected.val i)
  let remainingTailPermutation := invariantSubsetPermutation tailPermutation
    (complementInvariantPredicate tailPermutation tailSelection)
  let remainingHeadPermutation := invariantSubsetPermutation headPermutation
    (complementInvariantPredicate headPermutation selected)
  finiteCardinality ⟨equivariantAcyclicHeaderGraphListing remainingTails remainingHeads
    (complementHeaderOwner owner selected.val) remainingTailPermutation remainingHeadPermutation⟩ *
    finiteCardinality ⟨invariantPredicateListing
      (productListing remainingTails (subtypeListing heads selected.val))
      (remainingTailPermutation.product (invariantSubsetPermutation headPermutation selected))⟩

theorem equivariant_selected_sink_factor_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantMarkedSinkHeaderGraphListing tails heads owner selected.val
      tailPermutation headPermutation⟩ =
        equivariantSelectedSinkFactor tails heads owner tailPermutation headPermutation commutes selected := by
  let selectedTails := subtypeListing tails (fun v => selected.val (owner v))
  let remainingTails := subtypeListing tails (fun v => ¬ selected.val (owner v))
  let selectedHeads := subtypeListing heads selected.val
  let remainingHeads := subtypeListing heads (fun i => ¬ selected.val i)
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let leftTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation tailSelection)
  let rightTail := invariantSubsetPermutation tailPermutation tailSelection
  let leftHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  let rightHead := invariantSubsetPermutation headPermutation selected
  have relabeled := equivariant_marked_sink_header_count_relabel tails (sumListing remainingTails selectedTails)
    heads (sumListing remainingHeads selectedHeads)
    (unmarkedFirstPredicateLabels tailSelection.val) (unmarkedFirstPredicateLabels selected.val)
    owner (Sum.map (complementHeaderOwner owner selected.val) (selectedHeaderOwner owner selected.val))
    (unmarked_first_header_owner_commutes owner selected.val) selected.val rightSinkRequired
    (unmarked_first_right_sink_required_iff selected.val)
    tailPermutation (leftTail.sum rightTail) headPermutation (leftHead.sum rightHead)
    (unmarked_first_predicate_labels_commutes tailPermutation tailSelection)
    (unmarked_first_predicate_labels_commutes headPermutation selected)
  exact relabeled.trans (equivariant_sink_header_layer_count remainingTails selectedTails remainingHeads selectedHeads
    (complementHeaderOwner owner selected.val) (selectedHeaderOwner owner selected.val) leftTail rightTail leftHead rightHead)

end ReducibleFlow.Formal


module
public import EquivariantMarkedHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {I : Type v}

theorem predicate_split_left_source_required_iff (selected : I → Prop) (i : I) :
    leftSourceRequired ((predicateLabelIso selected).forward i) ↔ selected i := by
  classical
  change leftSourceRequired (predicateSplit selected i) ↔ selected i
  unfold predicateSplit
  by_cases member : selected i
  · rw [dif_pos member]
    exact ⟨fun _ => member, fun _ => True.intro⟩
  · rw [dif_neg member]
    exact ⟨False.elim, fun impossible => member impossible⟩

theorem equivariant_selected_source_header_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner selected.val
      tailPermutation headPermutation⟩ =
    finiteCardinality ⟨equivariantSourceHeaderLayerListing
      (subtypeListing tails (fun v => selected.val (owner v)))
      (subtypeListing tails (fun v => ¬ selected.val (owner v)))
      (subtypeListing heads selected.val) (subtypeListing heads (fun i => ¬ selected.val i))
      (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val)
      (invariantSubsetPermutation tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected))
      (invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)))
      (invariantSubsetPermutation headPermutation selected)
      (invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected))⟩ := by
  let selectedTails := subtypeListing tails (fun v => selected.val (owner v))
  let remainingTails := subtypeListing tails (fun v => ¬ selected.val (owner v))
  let selectedHeads := subtypeListing heads selected.val
  let remainingHeads := subtypeListing heads (fun i => ¬ selected.val i)
  let tailSelection := ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected
  let leftTail := invariantSubsetPermutation tailPermutation tailSelection
  let rightTail := invariantSubsetPermutation tailPermutation (complementInvariantPredicate tailPermutation tailSelection)
  let leftHead := invariantSubsetPermutation headPermutation selected
  let rightHead := invariantSubsetPermutation headPermutation (complementInvariantPredicate headPermutation selected)
  have relabeled := equivariant_marked_source_header_count_relabel tails (sumListing selectedTails remainingTails)
    heads (sumListing selectedHeads remainingHeads) (predicateLabelIso tailSelection.val) (predicateLabelIso selected.val)
    owner (Sum.map (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val))
    (selected_header_owner_split_commutes owner selected.val) selected.val leftSourceRequired
    (predicate_split_left_source_required_iff selected.val)
    tailPermutation (leftTail.sum rightTail) headPermutation (leftHead.sum rightHead)
    (invariant_subset_split_commutes tailPermutation tailSelection)
    (invariant_subset_split_commutes headPermutation selected)
  exact relabeled.trans (equivariant_marked_source_layer_count selectedTails remainingTails selectedHeads remainingHeads
    (selectedHeaderOwner owner selected.val) (complementHeaderOwner owner selected.val) leftTail rightTail leftHead rightHead)

def sourceOrbitSelectionPredicate (headPermutation : LabelIso I I)
    (selected : PermutationOrbit headPermutation → Prop) : InvariantPredicate headPermutation :=
  (invariantPredicateOrbitLabels headPermutation).backward selected

def equivariantSourceEventLabels (heads : FiniteListing I) (owner : V → I)
    (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : PermutationOrbit headPermutation → Prop) :
    LabelIso
      {graph : EquivariantAcyclicHeaderGraph owner tailPermutation headPermutation //
        SelectionHit (quotientListing heads (permutationOrbitSetoid headPermutation)).elements
          (Source (PermutationOrbitRelation (headerCondensation owner graph.val.val) headPermutation)) selected}
      (EquivariantMarkedSourceHeaderGraph owner (sourceOrbitSelectionPredicate headPermutation selected).val
        tailPermutation headPermutation) where
  forward := fun graph => ⟨⟨graph.val.val, (source_orbit_selection_iff heads headPermutation
    (header_condensation_permutation_invariant owner tailPermutation headPermutation commutes graph.val.property) selected).mp
      graph.property⟩, graph.val.property⟩
  backward := fun graph => ⟨⟨graph.val.val, graph.property⟩,
    (source_orbit_selection_iff heads headPermutation
      (header_condensation_permutation_invariant owner tailPermutation headPermutation commutes graph.property) selected).mpr
        graph.val.property⟩
  left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem equivariant_source_orbit_event_count (tails : FiniteListing V) (heads : FiniteListing I)
    (owner : V → I) (tailPermutation : LabelIso V V) (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : PermutationOrbit headPermutation → Prop) :
    finiteCardinality ⟨selectedEventListing
      (equivariantAcyclicHeaderGraphListing tails heads owner tailPermutation headPermutation)
      (quotientListing heads (permutationOrbitSetoid headPermutation))
      (fun graph orbit => Source
        (PermutationOrbitRelation (headerCondensation owner graph.val.val) headPermutation) orbit) selected⟩ =
      finiteCardinality ⟨equivariantMarkedSourceHeaderGraphListing tails heads owner
        (sourceOrbitSelectionPredicate headPermutation selected).val tailPermutation headPermutation⟩ := by
  let labels := equivariantSourceEventLabels heads owner tailPermutation headPermutation commutes selected
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

end ReducibleFlow.Formal


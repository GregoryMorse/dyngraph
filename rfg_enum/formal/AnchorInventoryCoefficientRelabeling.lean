module
public import CycleHistogramConjugacy
public import EquivariantSingleOrbitRelabeling
public import FinitePrefixSum

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {C : Type z}

open Classical

noncomputable def anchorPeriodInventoryCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) (length : Nat) : Nat :=
  if 0 < inventory (length + 1) then
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ *
    EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
      (removeOrbitInventory inventory (length + 1)) else 0

noncomputable def anchorInventoryCoefficient (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) : Nat :=
  NatPrefixSum (subtypeListing vertices selected.val.val).elements.length
    (anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory)

theorem restricted_invariant_labels_commute (labels : LabelIso V V) (permutation : LabelIso V V)
    (commutes : ∀ v, labels.forward (permutation.forward v) = permutation.forward (labels.forward v))
    (first second : InvariantPredicate permutation) (compatible : ∀ v, first.val v ↔ second.val (labels.forward v))
    (v : {v // first.val v}) :
    (restrictedLabelIso labels first.val second.val compatible).forward ((invariantSubsetPermutation permutation first).forward v) =
      (invariantSubsetPermutation permutation second).forward ((restrictedLabelIso labels first.val second.val compatible).forward v) :=
  Subtype.ext (commutes v.val)

theorem anchor_period_inventory_coefficient_relabel (vertices : FiniteListing V) (permutation : LabelIso V V)
    (labels : LabelIso V V) (commutes : ∀ v, labels.forward (permutation.forward v) = permutation.forward (labels.forward v))
    (anchor : V) (fixed : labels.forward anchor = anchor) (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v, second.val.val (labels.forward v) ↔ first.val.val v) (inventory : Nat → Nat) (length : Nat) :
    anchorPeriodInventoryCoefficient vertices permutation anchor first inventory length =
      anchorPeriodInventoryCoefficient vertices permutation anchor second inventory length := by
  let selectedLabels := restrictedLabelIso labels first.val.val second.val.val (fun v => (compatible v).symm)
  have anchorSame : selectedLabels.forward ⟨anchor, first.property⟩ = ⟨anchor, second.property⟩ := Subtype.ext fixed
  have left := (exact_single_orbit_number_relabel (subtypeListing vertices first.val.val) (subtypeListing vertices second.val.val)
    selectedLabels (invariantSubsetPermutation permutation first.val) (invariantSubsetPermutation permutation second.val)
    (restricted_invariant_labels_commute labels permutation commutes first.val second.val (fun v => (compatible v).symm))
    length ⟨anchor, first.property⟩).trans (congrArg
      (ExactSingleOrbitDecoratedNumber (subtypeListing vertices second.val.val) (invariantSubsetPermutation permutation second.val) length) anchorSame)
  have complementCompatible : ∀ v, ¬ first.val.val v ↔ ¬ second.val.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mp member),
      fun missing member => missing ((compatible v).mpr member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ first.val.val v) (fun v => ¬ second.val.val v) complementCompatible
  have right := equivariant_decorated_inventory_number_relabel (subtypeListing vertices (fun v => ¬ first.val.val v))
    (subtypeListing vertices (fun v => ¬ second.val.val v)) complementLabels
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation first.val))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation second.val))
    (restricted_invariant_labels_commute labels permutation commutes
      (complementInvariantPredicate permutation first.val) (complementInvariantPredicate permutation second.val) complementCompatible)
    (removeOrbitInventory inventory (length + 1))
  unfold anchorPeriodInventoryCoefficient
  by_cases present : 0 < inventory (length + 1)
  · rw [if_pos present, if_pos present]
    exact congr (congrArg Nat.mul left) right
  · rw [if_neg present, if_neg present]

theorem anchor_inventory_coefficient_relabel (vertices : FiniteListing V) (permutation : LabelIso V V)
    (labels : LabelIso V V) (commutes : ∀ v, labels.forward (permutation.forward v) = permutation.forward (labels.forward v))
    (anchor : V) (fixed : labels.forward anchor = anchor) (first second : AnchoredInvariantSelection permutation anchor)
    (compatible : ∀ v, second.val.val (labels.forward v) ↔ first.val.val v) (inventory : Nat → Nat) :
    anchorInventoryCoefficient vertices permutation anchor first inventory =
      anchorInventoryCoefficient vertices permutation anchor second inventory := by
  let selectedLabels := restrictedLabelIso labels first.val.val second.val.val (fun v => (compatible v).symm)
  have size := bijection_listing_length (subtypeListing vertices first.val.val) (subtypeListing vertices second.val.val)
    selectedLabels.forward selectedLabels.backward selectedLabels.left_inverse selectedLabels.right_inverse
  have weights : anchorPeriodInventoryCoefficient vertices permutation anchor first inventory =
      anchorPeriodInventoryCoefficient vertices permutation anchor second inventory := by
    funext length
    exact anchor_period_inventory_coefficient_relabel vertices permutation labels commutes anchor fixed first second compatible inventory length
  unfold anchorInventoryCoefficient
  rw [size, weights]

theorem anchor_inventory_coefficient_histogram (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (anchor : V)
    (first second : AnchoredInvariantSelection permutation anchor)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward first) =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).forward second)) (inventory : Nat → Nat) :
    anchorInventoryCoefficient vertices permutation anchor first inventory =
      anchorInventoryCoefficient vertices permutation anchor second inventory :=
  anchor_inventory_coefficient_relabel vertices permutation
    (anchoredCycleHistogramConjugacy cycles permutation sizes positive atlas tag respects anchor first second same)
    (anchored_cycle_histogram_conjugacy_commutes cycles permutation sizes positive atlas tag respects anchor first second same)
    anchor (anchored_cycle_histogram_conjugacy_fixes cycles permutation sizes positive atlas tag respects anchor first second same)
    first second (anchored_cycle_histogram_conjugacy_selected cycles permutation sizes positive atlas tag respects anchor first second same) inventory

theorem equivariant_inventory_coefficient_recurrence (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      ((anchoredInvariantSelectionListing vertices permutation anchor).elements.map
        (fun selected => anchorInventoryCoefficient vertices permutation anchor selected inventory)).sum :=
  equivariant_block_inventory_anchor_recurrence vertices permutation anchor inventory

end ReducibleFlow.Formal


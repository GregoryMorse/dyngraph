module
public import AnchorInventoryCoefficientRelabeling
public import NaturalHistogramGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {C : Type z}

open Classical

def cycleLengthSetoid (sizes : I → Nat) : Setoid I where
  r := fun i j => sizes i = sizes j
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev CycleLengthClass (sizes : I → Nat) := Quotient (cycleLengthSetoid sizes)

def cycleLengthTag (sizes : I → Nat) : I → CycleLengthClass sizes := Quotient.mk (cycleLengthSetoid sizes)

noncomputable def cycleLengthClassListing (cycles : FiniteListing I) (sizes : I → Nat) :
    FiniteListing (CycleLengthClass sizes) := quotientListing cycles (cycleLengthSetoid sizes)

theorem cycle_length_tag_respects (sizes : I → Nat) (i j : I) (same : cycleLengthTag sizes i = cycleLengthTag sizes j) :
    sizes i = sizes j := Quotient.exact same

noncomputable def anchoredInventoryProfileValue (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C) (anchor : V) (inventory : Nat → Nat) :
    FiberSelectionVector (remainingCycleListing cycles (atlas.labels.forward anchor).fst) (fun i => tag i.val) → Nat :=
  fiberConstantNatValue (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag)
    (fun selected => anchorInventoryCoefficient vertices permutation anchor
      ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected) inventory)

theorem anchored_inventory_cycle_weight_constant (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (anchor : V) (inventory : Nat → Nat)
    (first second : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst)
    (same : AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag first =
      AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag second) :
    anchorInventoryCoefficient vertices permutation anchor
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward first) inventory =
      anchorInventoryCoefficient vertices permutation anchor
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward second) inventory := by
  apply anchor_inventory_coefficient_histogram vertices cycles permutation sizes positive atlas tag respects anchor
  rw [(cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse first,
    (cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).right_inverse second]
  exact same

theorem anchored_inventory_profile_value_at (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (anchor : V) (inventory : Nat → Nat)
    (selected : UnrootedAnchorBlock I (atlas.labels.forward anchor).fst) :
    anchoredInventoryProfileValue vertices cycles permutation sizes positive atlas tag anchor inventory
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag selected) =
      anchorInventoryCoefficient vertices permutation anchor
        ((cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor).backward selected) inventory :=
  fiber_constant_nat_value_at _ _
    (anchored_inventory_cycle_weight_constant vertices cycles permutation sizes positive atlas tag respects anchor inventory) selected

set_option maxHeartbeats 800000 in
/-- The actual decorated-partition recurrence grouped by input-cycle
length multiplicities. Every coefficient is proved independent of the
chosen representative subset; its finite period sum is retained here. -/
theorem equivariant_inventory_cycle_histogram_recurrence (vertices : FiniteListing V) (cycles : FiniteListing I)
    (classes : FiniteListing C) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (anchor : V) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst) classes
        (fun i => tag i.val)).elements.map (fun counts =>
        (classes.elements.map (fun c => Binomial
          (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst) (fun i => tag i.val) c).elements.length
          (counts c).val)).prod *
        anchoredInventoryProfileValue vertices cycles permutation sizes positive atlas tag anchor inventory counts)).sum := by
  let labels := cycleAtlasAnchoredSelectionLabels permutation sizes positive atlas anchor
  have transported := weighted_sum_relabel (anchoredInvariantSelectionListing vertices permutation anchor)
    (anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst) labels
    (fun selected => anchorInventoryCoefficient vertices permutation anchor selected inventory)
    (fun selected => anchorInventoryCoefficient vertices permutation anchor (labels.backward selected) inventory)
    (fun selected => congrArg (fun s => anchorInventoryCoefficient vertices permutation anchor s inventory)
      (labels.left_inverse selected).symm)
  have values : ((anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst).elements.map
      (fun selected => anchorInventoryCoefficient vertices permutation anchor (labels.backward selected) inventory)).sum =
    ((anchoredCycleSelectionListing cycles (atlas.labels.forward anchor).fst).elements.map (fun selected =>
      anchoredInventoryProfileValue vertices cycles permutation sizes positive atlas tag anchor inventory
        (AnchoredCycleHistogram cycles (atlas.labels.forward anchor).fst tag selected))).sum :=
    congrArg List.sum (List.map_congr_left (fun selected _ =>
      (anchored_inventory_profile_value_at vertices cycles permutation sizes positive atlas tag respects anchor inventory selected).symm))
  exact (equivariant_inventory_coefficient_recurrence vertices permutation anchor inventory).trans
    (transported.trans (values.trans (anchored_cycle_histogram_nat_sum cycles classes (atlas.labels.forward anchor).fst tag
      (anchoredInventoryProfileValue vertices cycles permutation sizes positive atlas tag anchor inventory))))

theorem equivariant_inventory_length_histogram_recurrence (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V) (inventory : Nat → Nat) :
    EquivariantDecoratedInventoryNumber vertices permutation inventory =
      ((fiberSelectionVectorListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
        (cycleLengthClassListing cycles sizes) (fun i => cycleLengthTag sizes i.val)).elements.map (fun counts =>
        ((cycleLengthClassListing cycles sizes).elements.map (fun c => Binomial
          (tagFiberListing (remainingCycleListing cycles (atlas.labels.forward anchor).fst)
            (fun i => cycleLengthTag sizes i.val) c).elements.length (counts c).val)).prod *
        anchoredInventoryProfileValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) anchor inventory counts)).sum :=
  equivariant_inventory_cycle_histogram_recurrence vertices cycles (cycleLengthClassListing cycles sizes)
    permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes) anchor inventory

end ReducibleFlow.Formal


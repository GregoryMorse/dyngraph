module
public import EquivariantSourceInventoryRelabeling
public import CycleHistogramSelectionConjugacy
public import IntegerHistogramGrouping
public import EquivariantInventoryHistogramRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {C : Type z}

open Classical

theorem equivariant_source_inventory_convolution_histogram (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) (inventory : Nat → Nat) :
    equivariantSourceInventoryConvolution vertices permutation first inventory =
      equivariantSourceInventoryConvolution vertices permutation second inventory :=
  equivariant_source_inventory_convolution_relabel vertices vertices
    (cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same)
    permutation permutation
    (cycle_histogram_selection_conjugacy_commutes cycles permutation sizes positive atlas tag respects first second same)
    first second
    (fun v => (cycle_histogram_selection_conjugacy_selected cycles permutation sizes positive atlas tag respects first second same v).symm)
    inventory

noncomputable def acyclicInventoryProfileValue (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C) (inventory : Nat → Nat) :
    FiberSelectionVector cycles tag → Int :=
  fiberConstantIntegerValue (fiberSelectionVector cycles tag) (fun selected =>
    equivariantSourceInventoryConvolution vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) inventory)

theorem acyclic_inventory_cycle_weight_constant (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (inventory : Nat → Nat)
    (first second : I → Prop) (same : fiberSelectionVector cycles tag first = fiberSelectionVector cycles tag second) :
    equivariantSourceInventoryConvolution vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward first) inventory =
      equivariantSourceInventoryConvolution vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward second) inventory := by
  apply equivariant_source_inventory_convolution_histogram vertices cycles permutation sizes positive atlas tag respects
  unfold cycleSelectionHistogram
  rw [(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse first,
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse second]
  exact same

theorem acyclic_inventory_profile_value_at (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (inventory : Nat → Nat) (selected : I → Prop) :
    acyclicInventoryProfileValue vertices cycles permutation sizes positive atlas tag inventory
        (fiberSelectionVector cycles tag selected) =
      equivariantSourceInventoryConvolution vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) inventory :=
  fiber_constant_integer_value_at _ _
    (acyclic_inventory_cycle_weight_constant vertices cycles permutation sizes positive atlas tag respects inventory) selected

set_option maxHeartbeats 600000 in
/-- The literal invariant acyclic decorated-assembly count satisfies the
source recurrence grouped by input-cycle histograms. Repeated lengths
contribute the exact product of binomial multiplicities, and the table
coefficient is independent of the chosen representative cycle subset. -/
theorem equivariant_acyclic_cycle_histogram_recurrence (vertices : FiniteListing V) (cycles : FiniteListing I)
    (classes : FiniteListing C) (permutation : LabelIso V V) (sizes : I → Nat)
    (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
      ((fiberSelectionVectorListing cycles classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing cycles tag c).elements.length (counts c).val : Int))).prod *
        acyclicInventoryProfileValue vertices cycles permutation sizes positive atlas tag inventory counts)).sum := by
  let labels := cycleAtlasInvariantSelectionLabels permutation sizes positive atlas
  have transported := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing cycles.elements cycles.complete) labels
    (fun selected => equivariantSourceInventoryConvolution vertices permutation selected inventory)
    (fun selected => equivariantSourceInventoryConvolution vertices permutation (labels.backward selected) inventory)
    (fun selected => congrArg (fun s => equivariantSourceInventoryConvolution vertices permutation s inventory)
      (labels.left_inverse selected).symm)
  have values : ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      equivariantSourceInventoryConvolution vertices permutation (labels.backward selected) inventory)).sum =
    ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      acyclicInventoryProfileValue vertices cycles permutation sizes positive atlas tag inventory
        (fiberSelectionVector cycles tag selected))).sum :=
    congrArg List.sum (List.map_congr_left (fun selected _ =>
      (acyclic_inventory_profile_value_at vertices cycles permutation sizes positive atlas tag respects inventory selected).symm))
  exact (equivariant_acyclic_inventory_convolution vertices permutation inventory nonempty).trans
    (transported.trans (values.trans (subset_fiber_binomial_grouping cycles classes tag
      (acyclicInventoryProfileValue vertices cycles permutation sizes positive atlas tag inventory))))

theorem equivariant_acyclic_length_histogram_recurrence (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (inventory : Nat → Nat) (nonempty : Nonempty V) :
    (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) =
      ((fiberSelectionVectorListing cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes)).elements.map
        (fun counts => ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length (counts c).val : Int))).prod *
          acyclicInventoryProfileValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) inventory counts)).sum :=
  equivariant_acyclic_cycle_histogram_recurrence vertices cycles (cycleLengthClassListing cycles sizes)
    permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes) inventory nonempty

end ReducibleFlow.Formal


module
public import EquivariantReachedConvolutionRelabeling
public import CycleHistogramSelectionConjugacy
public import IntegerHistogramGrouping
public import EquivariantInventoryHistogramRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z p
variable {V : Type u} {I : Type w} {C : Type z} {P : Type p}

open Classical

theorem equivariant_reached_inventory_convolution_histogram (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) (inventory : Nat → Nat) :
    equivariantReachedInventoryConvolution pools poolPermutation vertices permutation first inventory =
      equivariantReachedInventoryConvolution pools poolPermutation vertices permutation second inventory :=
  equivariant_reached_inventory_convolution_relabel pools poolPermutation vertices vertices
    (cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same)
    permutation permutation
    (cycle_histogram_selection_conjugacy_commutes cycles permutation sizes positive atlas tag respects first second same)
    first second
    (fun v => (cycle_histogram_selection_conjugacy_selected cycles permutation sizes positive atlas tag respects first second same v).symm)
    inventory

noncomputable def reachableInventoryProfileValue (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (inventory : Nat → Nat) : FiberSelectionVector cycles tag → Int :=
  fiberConstantIntegerValue (fiberSelectionVector cycles tag) (fun selected =>
    equivariantReachedInventoryConvolution pools poolPermutation vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) inventory)

theorem reachable_inventory_cycle_weight_constant (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (inventory : Nat → Nat)
    (first second : I → Prop) (same : fiberSelectionVector cycles tag first = fiberSelectionVector cycles tag second) :
    equivariantReachedInventoryConvolution pools poolPermutation vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward first) inventory =
      equivariantReachedInventoryConvolution pools poolPermutation vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward second) inventory := by
  apply equivariant_reached_inventory_convolution_histogram pools poolPermutation vertices cycles permutation sizes positive atlas tag respects
  unfold cycleSelectionHistogram
  rw [(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse first,
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse second]
  exact same

theorem reachable_inventory_profile_value_at (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (inventory : Nat → Nat) (selected : I → Prop) :
    reachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag inventory
        (fiberSelectionVector cycles tag selected) =
      equivariantReachedInventoryConvolution pools poolPermutation vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) inventory :=
  fiber_constant_integer_value_at _ _
    (reachable_inventory_cycle_weight_constant pools poolPermutation vertices cycles permutation sizes positive atlas tag respects inventory) selected

set_option maxHeartbeats 600000 in
/-- The actual pool-reachable A-table recurrence grouped by input-cycle
histograms, with exact binomial multiplicities and a representative-
independent finite A/D inventory convolution for every proper support. -/
theorem equivariant_reachable_cycle_histogram_recurrence (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (classes : FiniteListing C)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (inventory : Nat → Nat) :
    (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((fiberSelectionVectorListing cycles classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing cycles tag c).elements.length (counts c).val : Int))).prod *
        reachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag inventory counts)).sum := by
  let labels := cycleAtlasInvariantSelectionLabels permutation sizes positive atlas
  have transported := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing cycles.elements cycles.complete) labels
    (fun selected => equivariantReachedInventoryConvolution pools poolPermutation vertices permutation selected inventory)
    (fun selected => equivariantReachedInventoryConvolution pools poolPermutation vertices permutation (labels.backward selected) inventory)
    (fun selected => congrArg (fun s => equivariantReachedInventoryConvolution pools poolPermutation vertices permutation s inventory)
      (labels.left_inverse selected).symm)
  have values : ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      equivariantReachedInventoryConvolution pools poolPermutation vertices permutation (labels.backward selected) inventory)).sum =
    ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      reachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag inventory
        (fiberSelectionVector cycles tag selected))).sum :=
    congrArg List.sum (List.map_congr_left (fun selected _ =>
      (reachable_inventory_profile_value_at pools poolPermutation vertices cycles permutation sizes positive atlas tag respects inventory selected).symm))
  have grouped := transported.trans (values.trans (subset_fiber_binomial_grouping cycles classes tag
    (reachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag inventory)))
  exact (equivariant_reachable_inventory_convolution pools poolPermutation vertices permutation inventory).trans
    (congrArg (fun value : Int => (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) *
      (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
        (PermutationOrbitInventory pools poolPermutation) inventory : Nat) - value) grouped)

theorem equivariant_reachable_length_histogram_recurrence (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (inventory : Nat → Nat) :
    (EquivariantReachableInventoryNumber pools poolPermutation vertices permutation inventory : Int) =
      (EquivariantAcyclicInventoryNumber vertices permutation inventory : Int) *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((fiberSelectionVectorListing cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes)).elements.map
        (fun counts => ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length (counts c).val : Int))).prod *
          reachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) inventory counts)).sum :=
  equivariant_reachable_cycle_histogram_recurrence pools poolPermutation vertices cycles (cycleLengthClassListing cycles sizes)
    permutation sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes) inventory

end ReducibleFlow.Formal


module
public import EquivariantMarkedReachedConvolutionRelabeling
public import MarkedCycleHistogramConjugacy
public import IntegerHistogramGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z p
variable {V : Type u} {I : Type w} {C : Type z} {P : Type p}

open Classical

theorem equivariant_marked_reached_inventory_convolution_histogram (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (marked : InvariantPredicate permutation)
    (markedRespects : ∀ i j, tag i = tag j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j))
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) (inventory : Nat → Nat) :
    equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked first inventory =
      equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked second inventory :=
  equivariant_marked_reached_inventory_convolution_relabel pools poolPermutation vertices vertices
    (cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same)
    permutation permutation
    (cycle_histogram_selection_conjugacy_commutes cycles permutation sizes positive atlas tag respects first second same)
    marked first marked second
    (fun vertex => (cycle_histogram_selection_conjugacy_marked cycles permutation sizes positive atlas tag respects
      marked first second markedRespects same vertex).symm)
    (fun vertex => (cycle_histogram_selection_conjugacy_selected cycles permutation sizes positive atlas tag respects first second same vertex).symm)
    inventory

noncomputable def markedReachableInventoryProfileValue (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (marked : InvariantPredicate permutation) (inventory : Nat → Nat) : FiberSelectionVector cycles tag → Int :=
  fiberConstantIntegerValue (fiberSelectionVector cycles tag) (fun selected =>
    equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) inventory)

theorem marked_reachable_inventory_cycle_weight_constant (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (marked : InvariantPredicate permutation)
    (markedRespects : ∀ i j, tag i = tag j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j))
    (inventory : Nat → Nat) (first second : I → Prop)
    (same : fiberSelectionVector cycles tag first = fiberSelectionVector cycles tag second) :
    equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward first) inventory =
      equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward second) inventory := by
  apply equivariant_marked_reached_inventory_convolution_histogram pools poolPermutation vertices cycles permutation sizes positive atlas
    tag respects marked markedRespects
  unfold cycleSelectionHistogram
  rw [(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse first,
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse second]
  exact same

theorem marked_reachable_inventory_profile_value_at (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (marked : InvariantPredicate permutation)
    (markedRespects : ∀ i j, tag i = tag j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j))
    (inventory : Nat → Nat) (selected : I → Prop) :
    markedReachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag marked inventory
        (fiberSelectionVector cycles tag selected) =
      equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) inventory :=
  fiber_constant_integer_value_at _ _
    (marked_reachable_inventory_cycle_weight_constant pools poolPermutation vertices cycles permutation sizes positive atlas
      tag respects marked markedRespects inventory) selected

set_option maxHeartbeats 800000 in
/-- The literal signed marked A recurrence grouped by cycle length and
mark status, with exact binomial multiplicities and no assumed table invariance. -/
theorem equivariant_marked_reachable_cycle_histogram_recurrence (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (classes : FiniteListing C)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (marked : InvariantPredicate permutation)
    (markedRespects : ∀ i j, tag i = tag j →
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked i ↔
        (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).forward marked j)) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((fiberSelectionVectorListing cycles classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing cycles tag c).elements.length (counts c).val : Int))).prod *
        markedReachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag marked inventory counts)).sum := by
  let labels := cycleAtlasInvariantSelectionLabels permutation sizes positive atlas
  have transported := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing cycles.elements cycles.complete) labels
    (fun selected => equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked selected inventory)
    (fun selected => equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked (labels.backward selected) inventory)
    (fun selected => congrArg (fun s => equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked s inventory)
      (labels.left_inverse selected).symm)
  have values : ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      equivariantMarkedReachedInventoryConvolution pools poolPermutation vertices permutation marked (labels.backward selected) inventory)).sum =
    ((predicateListing cycles.elements cycles.complete).elements.map (fun selected =>
      markedReachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag marked inventory
        (fiberSelectionVector cycles tag selected))).sum :=
    congrArg List.sum (List.map_congr_left (fun selected _ =>
      (marked_reachable_inventory_profile_value_at pools poolPermutation vertices cycles permutation sizes positive atlas
        tag respects marked markedRespects inventory selected).symm))
  have grouped := transported.trans (values.trans (subset_fiber_binomial_grouping cycles classes tag
    (markedReachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas tag marked inventory)))
  exact (equivariant_marked_reachable_inventory_convolution pools poolPermutation vertices permutation marked inventory).trans
    (congrArg (fun value : Int => EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
      (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
        (PermutationOrbitInventory pools poolPermutation) inventory : Nat) - value) grouped)

theorem equivariant_marked_reachable_length_status_histogram_recurrence (pools : FiniteListing P) (poolPermutation : LabelIso P P)
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (marked : InvariantPredicate permutation) (inventory : Nat → Nat) :
    EquivariantMarkedReachableInventoryNumber pools poolPermutation vertices permutation marked inventory =
      EquivariantFixedMarkedSinkInventoryNumber vertices permutation marked inventory *
        (2 ^ OrbitInventoryEdgeKernel pools.elements.length vertices.elements.length
          (PermutationOrbitInventory pools poolPermutation) inventory : Nat) -
      ((fiberSelectionVectorListing cycles (markedCycleLengthClassListing cycles permutation sizes positive atlas marked)
        (markedCycleLengthClassTag permutation sizes positive atlas marked)).elements.map (fun counts =>
          ((markedCycleLengthClassListing cycles permutation sizes positive atlas marked).elements.map (fun c =>
            (Binomial (tagFiberListing cycles (markedCycleLengthClassTag permutation sizes positive atlas marked) c).elements.length
              (counts c).val : Int))).prod *
          markedReachableInventoryProfileValue pools poolPermutation vertices cycles permutation sizes positive atlas
            (markedCycleLengthClassTag permutation sizes positive atlas marked) marked inventory counts)).sum :=
  equivariant_marked_reachable_cycle_histogram_recurrence pools poolPermutation vertices cycles
    (markedCycleLengthClassListing cycles permutation sizes positive atlas marked) permutation sizes positive atlas
    (markedCycleLengthClassTag permutation sizes positive atlas marked)
    (marked_cycle_length_class_tag_respects permutation sizes positive atlas marked) marked
    (marked_cycle_length_class_tag_marked permutation sizes positive atlas marked) inventory

end ReducibleFlow.Formal


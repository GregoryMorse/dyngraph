module
public import EquivariantProtectedRootInventoryFormula
public import CycleAtlasReturnOrbitSizes
public import FiberSelectionVectorTotals
public import CycleHistogramSelectionConjugacy
public import EquivariantInventoryHistogramRecurrence
public import IntegerHistogramGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {I : Type w} {C : Type z}

theorem equivariant_marked_return_core_cycle_histogram (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j)
    (first second : InvariantPredicate permutation)
    (same : cycleSelectionHistogram cycles permutation sizes positive atlas tag first =
      cycleSelectionHistogram cycles permutation sizes positive atlas tag second) :
    EquivariantMarkedReturnCoreNumber vertices permutation first =
      EquivariantMarkedReturnCoreNumber vertices permutation second :=
  equivariant_marked_return_core_number_relabel vertices vertices
    (cycleHistogramSelectionConjugacy cycles permutation sizes positive atlas tag respects first second same)
    permutation permutation
    (cycle_histogram_selection_conjugacy_commutes cycles permutation sizes positive atlas tag respects first second same)
    first second
    (cycle_histogram_selection_conjugacy_selected cycles permutation sizes positive atlas tag respects first second same)

theorem fixed_header_marked_cycle_core_constant (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (first second : I → Prop)
    (same : fiberSelectionVector cycles tag first = fiberSelectionVector cycles tag second) :
    EquivariantMarkedReturnCoreNumber vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward first) =
      EquivariantMarkedReturnCoreNumber vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward second) := by
  apply equivariant_marked_return_core_cycle_histogram vertices cycles permutation sizes positive atlas tag respects
  unfold cycleSelectionHistogram
  rw [(cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse first,
    (cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).right_inverse second]
  exact same

noncomputable def fixedHeaderMarkedCoreProfileValue (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C) : FiberSelectionVector cycles tag → Int :=
  fiberConstantIntegerValue (fiberSelectionVector cycles tag) (fun selected =>
    EquivariantMarkedReturnCoreNumber vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected))

theorem fixed_header_marked_core_profile_value_at (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (selected : I → Prop) :
    fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag
        (fiberSelectionVector cycles tag selected) =
      EquivariantMarkedReturnCoreNumber vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected) :=
  fiber_constant_integer_value_at _ _
    (fixed_header_marked_cycle_core_constant vertices cycles permutation sizes positive atlas tag respects) selected

theorem fixed_header_marked_core_profile_inventory_value_at (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (tag : I → C)
    (respects : ∀ i j, tag i = tag j → sizes i = sizes j) (selected : I → Prop) :
    fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag
        (fiberSelectionVector cycles tag selected) =
      ((equivariantMarkedPartitionInventorySupportListing vertices permutation
        ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected)).elements.map
          (fun inventory => EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
            vertices permutation ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected)
              inventory.val)).sum :=
  (fixed_header_marked_core_profile_value_at vertices cycles permutation sizes positive atlas tag respects selected).trans
    (equivariant_marked_return_core_inventory_sum vertices permutation
      ((cycleAtlasInvariantSelectionLabels permutation sizes positive atlas).backward selected))

/-- Exact binomial grouping of the literal fixed-header expression.
Its free-bit factor is explicit and the profile value is the signed
marked reachable inventory sum, independent of the chosen selection. -/
theorem equivariant_fixed_header_inventory_cycle_histogram_formula (vertices : FiniteListing V)
    (cycles : FiniteListing I) (classes : FiniteListing C) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j) :
    EquivariantFixedHeaderMarkedInventoryExpression vertices permutation =
      ((fiberSelectionVectorListing cycles classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing cycles tag c).elements.length (counts c).val : Int))).prod *
            (2 ^ (cycles.elements.length - (classes.elements.map (fun c => (counts c).val)).sum) : Nat) *
              fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag counts)).sum := by
  let labels := cycleAtlasInvariantSelectionLabels permutation sizes positive atlas
  let value := fun counts : FiberSelectionVector cycles tag =>
    fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag counts *
      (2 ^ (cycles.elements.length - (classes.elements.map (fun c => (counts c).val)).sum) : Nat)
  have transported := weighted_sum_relabel_integer (invariantPredicateListing vertices permutation)
    (predicateListing cycles.elements cycles.complete) labels
    (fun selected => EquivariantMarkedReturnCoreNumber vertices permutation selected *
      (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))
    (fun selected => EquivariantMarkedReturnCoreNumber vertices permutation (labels.backward selected) *
      (2 ^ (cycles.elements.length - selectionSize cycles.elements selected) : Nat)) (by
      intro selected
      rw [labels.left_inverse selected,
        equivariant_unmarked_return_choices_atlas vertices cycles permutation sizes positive atlas selected])
  have values := congrArg List.sum (List.map_congr_left (l :=
    (predicateListing cycles.elements cycles.complete).elements) (fun selected _ => by
      show EquivariantMarkedReturnCoreNumber vertices permutation (labels.backward selected) *
          (2 ^ (cycles.elements.length - selectionSize cycles.elements selected) : Nat) =
        value (fiberSelectionVector cycles tag selected)
      rw [← fixed_header_marked_core_profile_value_at vertices cycles permutation sizes positive atlas tag respects selected,
        ← fiber_selection_vector_total cycles classes tag selected]))
  have grouped := transported.trans (values.trans (subset_fiber_binomial_grouping cycles classes tag value))
  apply (equivariant_marked_support_inventory_expression vertices permutation).symm.trans (grouped.trans _)
  exact congrArg List.sum (List.map_congr_left (fun counts _ => by
    change _ * (_ * _) = _
    ac_rfl))

theorem actual_fixed_header_cycle_histogram_formula (vertices : FiniteListing V)
    (cycles : FiniteListing I) (classes : FiniteListing C) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (tag : I → C) (respects : ∀ i j, tag i = tag j → sizes i = sizes j) :
    (ActualFixedHeaderRegionNumber vertices permutation : Int) =
      ((fiberSelectionVectorListing cycles classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing cycles tag c).elements.length (counts c).val : Int))).prod *
            (2 ^ (cycles.elements.length - (classes.elements.map (fun c => (counts c).val)).sum) : Nat) *
              fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas tag counts)).sum :=
  (actual_fixed_header_marked_inventory_source_formula vertices permutation).trans
    (equivariant_fixed_header_inventory_cycle_histogram_formula vertices cycles classes permutation sizes positive atlas tag respects)

theorem actual_fixed_header_cycle_length_histogram_formula (vertices : FiniteListing V)
    (cycles : FiniteListing I) (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) :
    (ActualFixedHeaderRegionNumber vertices permutation : Int) =
      ((fiberSelectionVectorListing cycles (cycleLengthClassListing cycles sizes) (cycleLengthTag sizes)).elements.map
        (fun counts => ((cycleLengthClassListing cycles sizes).elements.map (fun c =>
          (Binomial (tagFiberListing cycles (cycleLengthTag sizes) c).elements.length (counts c).val : Int))).prod *
            (2 ^ (cycles.elements.length -
              ((cycleLengthClassListing cycles sizes).elements.map (fun c => (counts c).val)).sum) : Nat) *
              fixedHeaderMarkedCoreProfileValue vertices cycles permutation sizes positive atlas (cycleLengthTag sizes) counts)).sum :=
  actual_fixed_header_cycle_histogram_formula vertices cycles (cycleLengthClassListing cycles sizes) permutation
    sizes positive atlas (cycleLengthTag sizes) (cycle_length_tag_respects sizes)

end ReducibleFlow.Formal


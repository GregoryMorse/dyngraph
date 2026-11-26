module
public import EquivariantFixedHeaderMarkedSum

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u}

open Classical

theorem integer_weight_sum_over_tag_fibers {X : Type u} {I : Type w}
    [DecidableEq I] (population : List X) (tags : FiniteListing I) (tag : X → I) (weight : X → Int) :
    (population.map weight).sum =
      (tags.elements.map (fun value =>
        (population.map (fun item => if tag item = value then weight item else 0)).sum)).sum := by
  classical
  have grouped := weighted_tag_grouping_integer population tags tag weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  apply grouped.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro value _
  apply congrArg List.sum
  apply List.map_congr_left
  intro item _
  by_cases same : tag item = value
  · simp only [if_pos same]
  · simp only [if_neg same]

/-- Sum the signed marked reachable table over its complete finite
inventory support. No inventory component is discarded. -/
theorem equivariant_marked_return_core_inventory_sum (vertices : FiniteListing V)
    (permutation : LabelIso V V) (selected : InvariantPredicate permutation) :
    EquivariantMarkedReturnCoreNumber vertices permutation selected =
      ((equivariantMarkedPartitionInventorySupportListing vertices permutation selected).elements.map (fun inventory =>
        EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
          vertices permutation selected inventory.val)).sum := by
  classical
  let partitions := equivariantSaturatedMarkedSinkPartitionListing vertices permutation selected
  let support := equivariantMarkedPartitionInventorySupportListing vertices permutation selected
  let tag := finiteTagImageTag (fun partition : EquivariantSaturatedMarkedSinkPartition permutation selected =>
    PartitionBlockOrbitInventory vertices partition.val)
  let weight := equivariantSignedMarkedCoreWeight vertices permutation selected
    (fun partition => EquivariantSaturatedReachableMarkedPoolGraph partition sourceRootPoolPermutation)
    (equivariantSaturatedReachableMarkedPoolGraphListing unitListing sourceRootPoolPermutation vertices)
  change (partitions.elements.map weight).sum = _
  have grouped := integer_weight_sum_over_tag_fibers partitions.elements support tag weight
  have fibers : ∀ inventory : EquivariantMarkedPartitionInventorySupport vertices permutation selected,
      (partitions.elements.map (fun partition => if tag partition = inventory then weight partition else 0)).sum =
        EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
          vertices permutation selected inventory.val := by
    intro inventory
    exact equivariant_marked_reachable_inventory_tag_fiber unitListing sourceRootPoolPermutation
      vertices permutation selected inventory
  apply grouped.trans
  exact congrArg List.sum (List.map_congr_left (l := support.elements) (fun inventory _ => fibers inventory))

noncomputable def EquivariantFixedHeaderMarkedInventoryExpression (vertices : FiniteListing V)
    (permutation : LabelIso V V) : Int :=
  ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
    ((equivariantMarkedPartitionInventorySupportListing vertices permutation selected).elements.map (fun inventory =>
      EquivariantMarkedReachableInventoryNumber unitListing sourceRootPoolPermutation
        vertices permutation selected inventory.val)).sum *
          (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))).sum

theorem equivariant_marked_support_inventory_expression (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      EquivariantMarkedReturnCoreNumber vertices permutation selected *
        (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))).sum =
      EquivariantFixedHeaderMarkedInventoryExpression vertices permutation :=
  congrArg List.sum (List.map_congr_left (fun selected _ =>
    congrArg (fun count : Int => count * (EquivariantUnmarkedReturnChoices vertices permutation selected : Int))
      (equivariant_marked_return_core_inventory_sum vertices permutation selected)))

/-- The literal fixed-header region population equals the signed
reachable marked-inventory sum. The result also covers an empty
root complement, hence the one-vertex graph. -/
theorem equivariant_root_region_marked_inventory_formula {h : V} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (fixed : permutation.forward h = h) :
    (finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation h⟩ : Int) =
      EquivariantFixedHeaderMarkedInventoryExpression (subtypeListing vertices (fun v => v ≠ h))
        (fixedRootComplementPermutation permutation h fixed) :=
  (equivariant_root_region_marked_support_formula vertices permutation fixed).trans
    (equivariant_marked_support_inventory_expression (subtypeListing vertices (fun v => v ≠ h))
      (fixedRootComplementPermutation permutation h fixed))

theorem actual_fixed_header_marked_inventory_formula (vertices : FiniteListing V)
    (permutation : LabelIso V V) :
    (ActualFixedHeaderRegionNumber vertices permutation : Int) =
      EquivariantFixedHeaderMarkedInventoryExpression
        (subtypeListing (optionListing vertices) (fun v => v ≠ none))
        (fixedRootComplementPermutation (protectedOptionLabels permutation) none rfl) :=
  equivariant_root_region_marked_inventory_formula (optionListing vertices) (protectedOptionLabels permutation) rfl

end ReducibleFlow.Formal


module
public import NormalizedCycleAtlasContribution
public import FixedHeaderRegionConfigurations
public import AnchorInventoryPeriodFilters

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

noncomputable def selectedReturnCycleOffsets (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) :
    Fin ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1 + 1) → Nat :=
  normalizedCycleOffsets (selectedCycleListing cycles permutation sizes positive atlas selected.val)
    (selectedAnchorCycle permutation sizes positive atlas anchor selected)
    (fun i : SelectedCycleIndex permutation sizes positive atlas selected.val => sizes i.val) length

/-- Actual single-orbit content on any anchored selected support. The
normalization is constructed from all of its occupied cycle lengths. -/
theorem selected_single_orbit_content_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ =
      (length + 1) ^ ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1) *
        finiteCardinality ⟨pointedEquivariantRegionListing
          (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
          (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))⟩ :=
  exact_single_orbit_number_general_cycle_formula (subtypeListing vertices selected.val.val)
    (selectedCycleListing cycles permutation sizes positive atlas selected.val)
    (selectedAnchorCycle permutation sizes positive atlas anchor selected) (invariantSubsetPermutation permutation selected.val)
    (fun i : SelectedCycleIndex permutation sizes positive atlas selected.val => sizes i.val) (fun i => positive i.val)
    (selectedCycleAtlas permutation sizes positive atlas selected.val) length divides ⟨anchor, selected.property⟩

theorem selected_single_orbit_content_fixed_header_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val)
    (header : ReturnCycleVertex (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
    (fixed : (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)).forward header = header) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ =
      (length + 1) ^ ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1) *
        (returnFixedCycleListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)).elements.length *
        ActualFixedHeaderRegionNumber (subtypeListing
          (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)) (fun v => v ≠ header))
          (fixedRootComplementPermutation (returnCyclePermutation
            (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)) header fixed) := by
  rw [selected_single_orbit_content_formula vertices cycles permutation sizes positive atlas anchor selected length divides,
    pointed_equivariant_region_fixed_header_split _ _ header fixed, return_cycle_fixed_point_count]
  exact (Nat.mul_assoc _ _ _).symm

theorem selected_single_orbit_content_no_fixed_header (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val)
    (missing : ∀ i, selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length i ≠ 0) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ = 0 := by
  rw [selected_single_orbit_content_formula vertices cycles permutation sizes positive atlas anchor selected length divides,
    pointed_equivariant_region_no_fixed_points
      (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
      (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
      (fun h fixed => missing h.fst ((return_cycle_fixed_iff _ h).mp fixed)), Nat.mul_zero]

theorem anchor_period_inventory_content_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val) :
    anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory length =
      if 0 < inventory (length + 1) then
        ((length + 1) ^ ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1) *
          finiteCardinality ⟨pointedEquivariantRegionListing
            (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
            (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))⟩) *
        EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
          (removeOrbitInventory inventory (length + 1)) else 0 := by
  unfold anchorPeriodInventoryCoefficient
  rw [selected_single_orbit_content_formula vertices cycles permutation sizes positive atlas anchor selected length divides]

end ReducibleFlow.Formal


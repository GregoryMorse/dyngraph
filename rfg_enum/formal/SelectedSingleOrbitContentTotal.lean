module
public import NormalizedContentTermination

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

theorem selected_single_orbit_number_incompatible_cycle_zero (vertices : FiniteListing V) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (i : SelectedCycleIndex permutation sizes positive atlas selected.val) (missing : ¬ length + 1 ∣ sizes i.val) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ = 0 := by
  let vertex := atlas.labels.backward (cyclicAtlasOrigin sizes positive i.val)
  have member : selected.val.val vertex := i.property
  have returns := (cycle_atlas_exact_period atlas vertex).2.1
  change (permutation.power (sizes (atlas.labels.forward (atlas.labels.backward (cyclicAtlasOrigin sizes positive i.val))).fst)).forward vertex = vertex at returns
  rw [atlas.labels.right_inverse] at returns
  have restrictedReturns : ((invariantSubsetPermutation permutation selected.val).power (sizes i.val)).forward
      ⟨vertex, member⟩ = ⟨vertex, member⟩ :=
    Subtype.ext ((invariant_subset_power_value permutation selected.val (sizes i.val) ⟨vertex, member⟩).trans returns)
  exact exact_single_orbit_number_zero_of_nondvd (subtypeListing vertices selected.val.val)
    (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ ⟨vertex, member⟩
    (sizes i.val) restrictedReturns missing

/-- Content on an occupied cycle profile, including its incompatible
zero cases. Its nonzero branch counts literal return regions. -/
noncomputable def selectedSingleOrbitContent (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (atlas : PermutationCycleAtlas permutation sizes positive)
    (anchor : V) (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) : Nat :=
  if ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val then
    (length + 1) ^ ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1) *
      finiteCardinality ⟨pointedEquivariantRegionListing
        (returnCycleVertexListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
        (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))⟩
  else 0

theorem selected_single_orbit_content_total (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat) :
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ =
      selectedSingleOrbitContent cycles permutation sizes positive atlas anchor selected length := by
  unfold selectedSingleOrbitContent
  by_cases divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val
  · rw [if_pos divides]
    exact selected_single_orbit_content_formula vertices cycles permutation sizes positive atlas anchor selected length divides
  · rw [if_neg divides]
    have witness : ∃ i : SelectedCycleIndex permutation sizes positive atlas selected.val, ¬ length + 1 ∣ sizes i.val := by
      apply Classical.byContradiction
      intro absent
      apply divides
      intro i
      apply Classical.byContradiction
      intro missing
      exact absent ⟨i, missing⟩
    obtain ⟨i, missing⟩ := witness
    exact selected_single_orbit_number_incompatible_cycle_zero vertices permutation sizes positive atlas anchor selected length i missing

theorem anchor_period_inventory_content_total (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (inventory : Nat → Nat) (length : Nat) :
    anchorPeriodInventoryCoefficient vertices permutation anchor selected inventory length =
      if 0 < inventory (length + 1) then
        selectedSingleOrbitContent cycles permutation sizes positive atlas anchor selected length *
          EquivariantDecoratedInventoryNumber (subtypeListing vertices (fun v => ¬ selected.val.val v))
            (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected.val))
            (removeOrbitInventory inventory (length + 1)) else 0 := by
  unfold anchorPeriodInventoryCoefficient
  rw [selected_single_orbit_content_total vertices cycles permutation sizes positive atlas anchor selected length]

/-- The explicit return profile is obtained by deleting the fixed
header's unit cycle; no distinctness of cycle lengths is assumed. -/
theorem selected_single_orbit_content_gamma_formula (vertices : FiniteListing V) (cycles : FiniteListing I)
    (permutation : LabelIso V V) (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (atlas : PermutationCycleAtlas permutation sizes positive) (anchor : V)
    (selected : AnchoredInvariantSelection permutation anchor) (length : Nat)
    (divides : ∀ i : SelectedCycleIndex permutation sizes positive atlas selected.val, length + 1 ∣ sizes i.val)
    (header : ReturnCycleVertex (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length))
    (fixed : (returnCyclePermutation (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)).forward header = header) :
    let offsets := selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length
    ExactSingleOrbitDecoratedNumber (subtypeListing vertices selected.val.val)
      (invariantSubsetPermutation permutation selected.val) length ⟨anchor, selected.property⟩ =
      (length + 1) ^ ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1) *
        (returnFixedCycleListing offsets).elements.length *
        ActualFixedHeaderRegionNumber
          (cyclicAtlasVertexListing (subtypeListing (finListing _) (fun i => i ≠ header.fst)) (fun i => offsets i.val + 1))
          (cyclicAtlasPermutation (fun i : RootComplement header.fst => offsets i.val + 1) (fun i => Nat.zero_lt_succ (offsets i.val))) := by
  dsimp only
  exact (selected_single_orbit_content_fixed_header_formula vertices cycles permutation sizes positive atlas anchor selected length divides header fixed).trans
    (congrArg (fun number =>
      (length + 1) ^ ((selectedCycleListing cycles permutation sizes positive atlas selected.val).elements.length - 1) *
        (returnFixedCycleListing (selectedReturnCycleOffsets cycles permutation sizes positive atlas anchor selected length)).elements.length * number)
      (actual_return_fixed_header_profile_count _ header fixed))

end ReducibleFlow.Formal


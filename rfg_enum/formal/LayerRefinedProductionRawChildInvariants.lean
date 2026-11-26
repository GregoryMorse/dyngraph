module
public import LayerRefinedProductionRawFixedChildEmission

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- A literal eligible row lies in its own tag fiber. Its exact
binomial multiplicity is therefore positive before any signed sieve. -/
theorem layer_refined_production_literal_cell_positive (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : Sum C F → Prop)
    (regimes : {v : Sum C F // selected v} → LayerIncomingRegime) (source : F)
    (row : LayerCurrentSourceTargets plan selected regimes source → Prop) :
    0 < layerCurrentDegreeCellCoefficient cones frees plan selected regimes source
      (layerCurrentDegreeTag cones frees plan selected regimes source row) := by
  let rows := predicateListing
    (layerCurrentSourceTargetListing cones frees plan selected regimes source).elements
    (layerCurrentSourceTargetListing cones frees plan selected regimes source).complete
  let fiber := tagFiberListing rows (layerCurrentDegreeTag cones frees plan selected regimes source)
    (layerCurrentDegreeTag cones frees plan selected regimes source row)
  have count := layer_current_source_degree_tag_count cones frees plan selected regimes source
    (layerCurrentDegreeTag cones frees plan selected regimes source row)
  change finiteCardinality ⟨fiber⟩ = layerCurrentDegreeCellCoefficient cones frees plan selected regimes
    source (layerCurrentDegreeTag cones frees plan selected regimes source row) at count
  rw [cardinality_from_listing _ fiber] at count
  rw [← count]
  exact finite_listing_positive fiber ⟨row, rfl⟩

theorem layer_refined_production_literal_cells_supported (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    (frees.elements.map (fun source =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes source
        (layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source)))).prod ≠ 0 := by
  have positive : ∀ entries : List F, 0 < (entries.map (fun source =>
      layerCurrentDegreeCellCoefficient cones frees plan selected.val regimes source
        (layerCurrentDegreeTag cones frees plan selected.val regimes source (rows source)))).prod := by
    intro entries
    induction entries with
    | nil => exact Nat.zero_lt_one
    | cons source tail ih =>
      exact Nat.mul_pos
        (layer_refined_production_literal_cell_positive cones frees plan selected.val regimes source (rows source)) ih
  exact Nat.ne_of_gt (positive frees.elements)

theorem layer_refined_production_raw_child_previous_zero (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerRefinedProductionPreviousZero (layerSelectionSuccessor plan selected)
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes old rows) :=
  layer_refined_production_supported_previous_zero cones frees plan selected regimes old idle _
    (layer_refined_production_literal_cells_supported cones frees plan selected regimes rows)

theorem layer_refined_production_raw_child_idle (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (old : LayerTrackedValues F) (idle : LayerIdleSourceCounterInvariant plan old)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerIdleSourceCounterInvariant (layerSelectionSuccessor plan selected)
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes old rows) :=
  layer_refined_production_supported_prefix_idle cones frees plan selected regimes old idle _
    (layer_refined_production_literal_cells_supported cones frees plan selected regimes rows)

theorem layer_refined_production_raw_child_returns (cones : FiniteListing C)
    (frees : FiniteListing F) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (regimes : {v : Sum C F // selected.val v} → LayerIncomingRegime)
    (enabled : LayerRegimeAssignmentEnabled (LayerNextProfiles plan selected.val) regimes)
    (old : LayerTrackedValues F) (returns : LayerReturnCounterInvariant plan old)
    (rows : LayerRegimeSourceRows (LayerNextProfiles plan selected.val) regimes) :
    LayerReturnCounterInvariant (layerSelectionSuccessor plan selected)
      (layerRefinedProductionSourceRowsValues cones frees plan selected regimes old rows) := by
  have actual := layer_raw_return_counter_invariant_next cones frees plan selected
    (layerCurrentRowsConfiguration plan selected regimes enabled rows) old returns
  rw [layer_current_degree_values_raw] at actual
  exact actual

end ReducibleFlow.Formal



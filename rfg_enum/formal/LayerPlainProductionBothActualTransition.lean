module
public import LayerPlainProductionClassOutputs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

/-- Filling omitted singleton rows recovers the original all-source
coefficient exactly, including branches with coefficient zero. -/
theorem layer_plain_active_full_weight (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (rows : LayerPlainProductionActiveRows summary populations) :
    layerNumericPlainRawMatrixWeight summary populations (layerPlainProductionActiveFullCounts summary populations rows) =
      layerPlainProductionActiveRowsCoefficient summary populations rows := by
  have active := layer_plain_pruned_matrix_active_coefficient summary populations guard
    (layerPlainProductionActiveRowsExtend summary populations rows)
  rw [layer_plain_active_rows_restrict_extend] at active
  exact (layer_numeric_plain_composition_coefficient_exact summary populations
    (layerPlainPrunedMatrixExtend summary populations
      (layerPlainProductionActiveRowsExtend summary populations rows))).symm.trans
      ((layer_plain_pruned_matrix_coefficient summary populations
        (layerPlainProductionActiveRowsExtend summary populations rows)).trans active)

theorem layer_plain_active_nonzero_raw_support (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainRawPopulation frees plan selected.val old))
    (nonzero : layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0) :
    layerPlainRawMatrixWeight frees plan selected.val old summary
      (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses
        (layerPlainPrunedMatrixExtend summary (layerPlainRawPopulation frees plan selected.val old)
          (layerPlainProductionActiveRowsExtend summary (layerPlainRawPopulation frees plan selected.val old) rows))) ≠ 0 := by
  change layerNumericPlainRawMatrixWeight summary (layerPlainRawPopulation frees plan selected.val old)
    (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows) ≠ 0
  rw [layer_plain_active_full_weight summary _ (layer_plain_actual_source_population_guard frees plan selected old valid)]
  exact nonzero

theorem layer_plain_actual_active_return_increment (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainRawPopulation frees plan selected.val old))
    (nonzero : layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0) :
    layerNumericPlainRawReturnIncrement
      (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows) =
        layerPlainProductionPlacedReturnIncrement
          (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows) := by
  apply layer_plain_production_return_increment_exact summary
    (layerPlainRawPopulation frees plan selected.val old)
    (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows)
    (layer_plain_actual_source_population_guard frees plan selected old valid)
  rw [layer_plain_active_full_weight summary _ (layer_plain_actual_source_population_guard frees plan selected old valid)]
  exact nonzero

/-- Both coordinates of the actual class transition, with arbitrary
joint continuation weights, are compiled by the numeric cache table. -/
theorem layer_plain_actual_active_both_observation (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) :
    ((layerPlainProductionActiveRowsListing summary (layerPlainRawPopulation frees plan selected.val old)).elements.map (fun rows =>
      (layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows : Int) *
        observe (layerPlainProductionClassList (layerPlainProductionOlderCounts
          (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows)),
          layerNumericPlainRawReturnIncrement
            (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows)))).sum =
      weightedTableObservation
        (layerPlainProductionBothCacheTable (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary)
        observe := by
  have known := layer_plain_actual_both_cache_table_observation frees plan selected old valid guard summary observe
  refine Eq.trans ?_ known
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  by_cases nonzero :
      layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0
  · rw [layer_plain_actual_cache_both_output_key frees plan selected old valid guard summary rows,
      layer_plain_actual_active_return_increment frees plan selected old valid summary rows nonzero]
  · have zero : layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows = 0 :=
      Classical.byContradiction (fun different => nonzero different)
    rw [zero, Int.natCast_zero, Int.zero_mul, Int.zero_mul]

/-- The original full fixed-alphabet transition is exactly the
cache-only _both_cls table, not a compiler for unrelated output keys. -/
theorem layer_plain_actual_raw_both_table_observation (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary) (observe : LayerPlainProductionClassKey → Int) :
    ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
      (layerPlainRawMatrixWeight frees plan selected.val old summary matrix : Int) *
        observe (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
          layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)))).sum =
      weightedTableObservation
        (layerPlainProductionBothCacheTable (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary)
        observe := by
  exact (layer_plain_raw_active_weighted_sum frees plan selected old valid summary
    (fun matrix => observe
      (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
        layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)))).trans
    (layer_plain_actual_active_both_observation frees plan selected old valid guard summary observe)

theorem layer_plain_actual_raw_both_table_lookup (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary) (key : LayerPlainProductionClassKey) :
    weightedTableLookup
      (layerPlainProductionBothCacheTable (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary) key =
        ((layerPlainRawMatrixListing frees plan selected.val old).elements.map (fun matrix =>
          (layerPlainRawMatrixWeight frees plan selected.val old summary matrix : Int) *
            (if (layerPlainProductionClassList (layerPlainProductionOlderCounts (fun source cell => (matrix source cell).val)),
              layerNumericPlainRawReturnIncrement (fun source cell => (matrix source cell).val)) = key then 1 else 0))).sum :=
  (layer_plain_actual_raw_both_table_observation frees plan selected old valid guard summary
    (fun candidate => if candidate = key then 1 else 0)).symm

/-- The child cache is constructed from the same numeric output class
key. The return-shot coordinate is retained separately for key shifts. -/
theorem layer_plain_actual_active_successor_cache [DecidableEq F] (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old)
    (guard : LayerNumericPlainPopulationGuard (layerPlainCountStateOfPlan frees plan old).populations)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainProductionActiveRows summary (layerPlainRawPopulation frees plan selected.val old))
    (nonzero : layerPlainProductionActiveRowsCoefficient summary (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    let populations := layerPlainRawPopulation frees plan selected.val old
    let matrix := numericPopulationRowsMatrix populations layerOutgoingCellClasses
      (layerPlainPrunedMatrixExtend summary populations (layerPlainProductionActiveRowsExtend summary populations rows))
    let outcome := layerPlainProductionCacheBothOutputKey
      (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
      (layerPlainProductionCacheActiveToBoth
        (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
        ((layerPlainProductionActualCacheRowLabels frees plan selected old valid guard summary).forward rows))
    layerPlainProductionCacheData (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix
      (layer_plain_active_nonzero_raw_support frees plan selected old valid summary rows nonzero) chosen selectionMatch) =
        layerPlainProductionCacheNext (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) chosen
          (populations ((.unplaced, false), (false, true)))
          (fun positive => layerPlainProductionClassLookup outcome.fst positive)
          (decide (0 < populations ((.unplaced, true), (false, true)))) := by
  dsimp only
  have outcome := congrArg Prod.fst (layer_plain_actual_cache_both_output_key frees plan selected old valid guard summary rows)
  have merged :
      (fun positive => layerPlainProductionClassLookup
        (layerPlainProductionCacheBothOutputKey
          (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
          (layerPlainProductionCacheActiveToBoth
            (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)) summary
            ((layerPlainProductionActualCacheRowLabels frees plan selected old valid guard summary).forward rows))).fst positive) =
      layerPlainProductionOlderCounts
        (layerPlainProductionActiveFullCounts summary (layerPlainRawPopulation frees plan selected.val old) rows) := by
    funext positive
    rw [outcome, layer_plain_production_class_lookup]
  rw [merged]
  exact layer_plain_supported_successor_cache_exact frees plan selected old valid summary
    (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses
      (layerPlainPrunedMatrixExtend summary (layerPlainRawPopulation frees plan selected.val old)
        (layerPlainProductionActiveRowsExtend summary (layerPlainRawPopulation frees plan selected.val old) rows)))
    (layer_plain_active_nonzero_raw_support frees plan selected old valid summary rows nonzero) chosen selectionMatch

end ReducibleFlow.Formal


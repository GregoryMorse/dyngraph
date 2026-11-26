module
public import LayerPlainPrunedMatrices
public import LayerPlainNumericalCompositionStep

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

theorem layer_plain_pruned_nonzero_raw_support (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (summary : LayerPlainRegimeSummary)
    (rows : LayerPlainPrunedMatrixRows summary (layerPlainRawPopulation frees plan selected.val old))
    (nonzero : layerPlainPrunedMatrixCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0) :
    layerPlainRawMatrixWeight frees plan selected.val old summary
      (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses
        (layerPlainPrunedMatrixExtend summary (layerPlainRawPopulation frees plan selected.val old) rows)) ≠ 0 := by
  apply layer_plain_composition_nonzero_raw_support frees plan selected old summary
  rw [layer_plain_pruned_matrix_coefficient]
  exact nonzero

/-- The transition now computes only the nonzero variable-alphabet
compositions. Zero products are dropped before creating any successor.
Nonzero products use the already verified direct numerical successor. -/
noncomputable def layerPlainPrunedNumericalTerm [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c))
    (rows : LayerPlainPrunedMatrixRows summary (layerPlainRawPopulation frees plan selected.val old)) : Int :=
  let populations := layerPlainRawPopulation frees plan selected.val old
  let padded := layerPlainPrunedMatrixExtend summary populations rows
  let matrix := numericPopulationRowsMatrix populations layerOutgoingCellClasses padded
  if nonzero : layerPlainPrunedMatrixCoefficient summary populations rows ≠ 0 then
    (layerPlainPrunedMatrixCoefficient summary populations rows : Int) *
      weightedTableLookup (layerPlainCountShiftedTable cones layers
        (layerPlainSupportedNumericalSuccessor frees plan selected old summary matrix
          (layer_plain_pruned_nonzero_raw_support frees plan selected old summary rows nonzero)
          chosen selectionMatch)
        (layerPlainKeyShift (layerTrackedPlainKey frees old)
          (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((padded source).val cell).val),
            layerDegreePositiveBit summary.returnDirect))) key
  else 0

theorem layer_plain_pruned_numerical_term_eq [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c))
    (rows : LayerPlainPrunedMatrixRows summary (layerPlainRawPopulation frees plan selected.val old)) :
    layerPlainPrunedNumericalTerm cones frees layers plan selected old summary key chosen selectionMatch rows =
      let populations := layerPlainRawPopulation frees plan selected.val old
      let padded := layerPlainPrunedMatrixExtend summary populations rows
      (layerPlainPrunedMatrixCoefficient summary populations rows : Int) *
        weightedTableLookup (layerPlainCountShiftedTable cones layers
          (layerPlainRawCountSuccessor frees plan selected old summary
            (numericPopulationRowsMatrix populations layerOutgoingCellClasses padded))
          (layerPlainKeyShift (layerTrackedPlainKey frees old)
            (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((padded source).val cell).val),
              layerDegreePositiveBit summary.returnDirect))) key := by
  dsimp only [layerPlainPrunedNumericalTerm]
  by_cases nonzero : layerPlainPrunedMatrixCoefficient summary
      (layerPlainRawPopulation frees plan selected.val old) rows ≠ 0
  · rw [dif_pos nonzero]
    rw [layer_plain_supported_numerical_successor_eq frees plan selected old summary
      (numericPopulationRowsMatrix (layerPlainRawPopulation frees plan selected.val old) layerOutgoingCellClasses
        (layerPlainPrunedMatrixExtend summary (layerPlainRawPopulation frees plan selected.val old) rows))
      (layer_plain_pruned_nonzero_raw_support frees plan selected old summary rows nonzero) chosen selectionMatch]
  · have zero : layerPlainPrunedMatrixCoefficient summary
        (layerPlainRawPopulation frees plan selected.val old) rows = 0 :=
      Classical.byContradiction (fun different => nonzero different)
    rw [dif_neg nonzero, zero, Int.natCast_zero, Int.zero_mul]

noncomputable def layerPlainPrunedNumericalContinuation [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) : Int :=
  ((layerPlainPrunedMatrixRowsListing summary (layerPlainRawPopulation frees plan selected.val old)).elements.map
    (layerPlainPrunedNumericalTerm cones frees layers plan selected old summary key chosen selectionMatch)).sum

/-- Exact pruning of the full supported direct-successor loop with its
absolute-key restoration and child-table lookup preserved. -/
theorem layer_plain_pruned_numerical_continuation_eq [DecidableEq F] (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (summary : LayerPlainRegimeSummary) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerPlainNumericalCompositionContinuation cones frees layers plan selected old summary key chosen selectionMatch =
      layerPlainPrunedNumericalContinuation cones frees layers plan selected old summary key chosen selectionMatch := by
  let populations := layerPlainRawPopulation frees plan selected.val old
  let value := fun rows : LayerPlainCompositionRows populations =>
    weightedTableLookup (layerPlainCountShiftedTable cones layers
      (layerPlainRawCountSuccessor frees plan selected old summary
        (numericPopulationRowsMatrix populations layerOutgoingCellClasses rows))
      (layerPlainKeyShift (layerTrackedPlainKey frees old)
        (summary.direct, layerNumericPlainRawReturnIncrement (fun source cell => ((rows source).val cell).val),
          layerDegreePositiveBit summary.returnDirect))) key
  have full :
      layerPlainNumericalCompositionContinuation cones frees layers plan selected old summary key chosen selectionMatch =
        ((layerPlainCompositionRowsListing populations).elements.map (fun rows =>
          (layerNumericPlainCompositionCoefficient summary populations rows : Int) * value rows)).sum := by
    unfold layerPlainNumericalCompositionContinuation
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    exact layer_plain_numerical_composition_term_eq cones frees layers plan selected old summary key
      chosen selectionMatch rows
  have pruned :
      ((layerPlainPrunedMatrixRowsListing summary populations).elements.map (fun rows =>
        (layerPlainPrunedMatrixCoefficient summary populations rows : Int) *
          value (layerPlainPrunedMatrixExtend summary populations rows))).sum =
        layerPlainPrunedNumericalContinuation cones frees layers plan selected old summary key chosen selectionMatch := by
    unfold layerPlainPrunedNumericalContinuation
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    exact (layer_plain_pruned_numerical_term_eq cones frees layers plan selected old summary key
      chosen selectionMatch rows).symm
  exact full.trans ((layer_plain_pruned_matrix_weighted_sum summary populations value).trans pruned)

/-- The complete noninitial signed step now uses the shorter technology
alphabets simultaneously, retaining the fresh four-picker composition
and the exact signed cone/return packet. -/
theorem layer_plain_signed_step_pruned_compositions [DecidableEq F]
    (cones : FiniteListing C) (frees : FiniteListing F) (layers : Nat)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) (later : plan.depth ≠ 0)
    (old : LayerTrackedValues F) (key : Nat × Nat × Bool)
    (chosen : C → Bool) (selectionMatch : ∀ c, chosen c = true ↔ selected.val (.inl c)) :
    layerFuturePlainSignedStep cones frees layers plan selected old key =
      ((numericPopulationRowListing (layerRegimeFreshListing frees plan selected).elements.length
        layerOutgoingCellClasses).elements.map (fun fresh =>
          (numericSequentialMultinomial (layerRegimeFreshListing frees plan selected).elements.length
            (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
              layerOutgoingCellClasses fresh).val : Int) *
            layerNumericPacketTransition
              (layerConePickerKindCount .plain (layerSelectedConeProfileKinds cones plan selected))
              (layerConePickerKindCount .single (layerSelectedConeProfileKinds cones plan selected))
              (layerConePickerKindCount .late (layerSelectedConeProfileKinds cones plan selected))
              (decide (0 < (layerSelectedReturnListing frees plan selected).elements.length))
              (fun code => (fresh.val code).val)
              (fun summary => layerPlainPrunedNumericalContinuation cones frees layers plan selected old summary key
                chosen selectionMatch))).sum := by
  rw [layer_plain_signed_step_numerical_compositions cones frees layers plan selected later old key chosen selectionMatch]
  apply congrArg List.sum
  apply List.map_congr_left
  intro fresh _
  apply congrArg (fun transition => (numericSequentialMultinomial
    (layerRegimeFreshListing frees plan selected).elements.length
    (numericPopulationParts (layerRegimeFreshListing frees plan selected).elements.length
      layerOutgoingCellClasses fresh).val : Int) * transition)
  apply layer_numeric_packet_continuation_congr
  intro summary
  exact layer_plain_pruned_numerical_continuation_eq cones frees layers plan selected old summary key
    chosen selectionMatch

end ReducibleFlow.Formal


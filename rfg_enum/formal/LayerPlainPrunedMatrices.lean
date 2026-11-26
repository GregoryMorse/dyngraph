module
public import LayerPlainPrunedWeights
public import LayerPlainCompositionCompiler

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def layerPlainProductionFirstCell (targets : Nat) (oldClass eligible : Bool) :
    LayerPlainProductionCell targets oldClass eligible :=
  ⟨(oldClass, false), by
    cases oldClass <;> simp [layerNumericPlainCellCoefficient]
    ⟩

/-- An explicit fallback is needed only for the total dependent-product
listing. All population is assigned to the first production cell. -/
def layerPlainPrunedRowFallback (total targets : Nat) (oldClass eligible : Bool) :
    LayerPlainPrunedRow total targets oldClass eligible :=
  ⟨fun cell => ⟨if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0,
    by split <;> omega⟩, by
    change ((layerPlainProductionCellListing targets oldClass eligible).elements.map
      (fun cell => if cell = layerPlainProductionFirstCell targets oldClass eligible then total else 0)).sum = total
    exact sum_map_single_weight (layerPlainProductionCellListing targets oldClass eligible).nodup
      (layerPlainProductionFirstCell targets oldClass eligible)
      ((layerPlainProductionCellListing targets oldClass eligible).complete _) total⟩

abbrev LayerPlainPrunedMatrixRows (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) :=
  ∀ tag : LayerPlainSourceTag, LayerPlainPrunedRow (populations tag)
    (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
    (layerNumericCohortSourceData summary tag.fst).snd

/-- Only variable-length, nonzero technology alphabets are enumerated.
The data of this listing are executable and duplicate-free. -/
def layerPlainPrunedMatrixRowsListing (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) : FiniteListing (LayerPlainPrunedMatrixRows summary populations) :=
  computablePiListing layerPlainSourceTagListing
    (fun tag => numericPopulationRowListing (populations tag)
      (layerPlainProductionCellListing (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
        (layerNumericCohortSourceData summary tag.fst).snd))
    (fun tag => layerPlainPrunedRowFallback (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd)

def layerPlainPrunedMatrixExtend (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainPrunedMatrixRows summary populations) :
    LayerPlainCompositionRows populations := fun tag =>
  (layerPlainPrunedRowExtend (populations tag) (layerNumericCohortSourceData summary tag.fst).fst
    tag.snd.fst (layerNumericCohortSourceData summary tag.fst).snd (rows tag)).val

def LayerPlainMatrixCellSupport (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainCompositionRows populations) : Prop :=
  ∀ tag, LayerPlainFourRowSupport (layerNumericCohortSourceData summary tag.fst).fst
    tag.snd.fst (layerNumericCohortSourceData summary tag.fst).snd (rows tag)

def layerPlainPrunedMatrixLabels (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) :
    LabelIso (LayerPlainPrunedMatrixRows summary populations)
      {rows : LayerPlainCompositionRows populations // LayerPlainMatrixCellSupport summary populations rows} where
  forward rows := ⟨layerPlainPrunedMatrixExtend summary populations rows, fun tag =>
    (layerPlainPrunedRowExtend (populations tag) (layerNumericCohortSourceData summary tag.fst).fst
      tag.snd.fst (layerNumericCohortSourceData summary tag.fst).snd (rows tag)).property⟩
  backward rows := fun tag =>
    layerPlainPrunedRowRestrict (populations tag) (layerNumericCohortSourceData summary tag.fst).fst
      tag.snd.fst (layerNumericCohortSourceData summary tag.fst).snd ⟨rows.val tag, rows.property tag⟩
  left_inverse rows := by
    funext tag
    exact layer_plain_pruned_row_restrict_extend _ _ _ _ (rows tag)
  right_inverse rows := by
    apply Subtype.ext
    funext tag
    have same := layer_plain_pruned_row_extend_restrict (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd ⟨rows.val tag, rows.property tag⟩
    exact congrArg Subtype.val same

def layerPlainPrunedMatrixCoefficient (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainPrunedMatrixRows summary populations) : Nat :=
  (layerPlainSourceTagListing.elements.map (fun tag => layerPlainPrunedRowCoefficient (populations tag)
    (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
    (layerNumericCohortSourceData summary tag.fst).snd (rows tag))).prod

theorem layer_plain_pruned_matrix_coefficient (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainPrunedMatrixRows summary populations) :
    layerNumericPlainCompositionCoefficient summary populations (layerPlainPrunedMatrixExtend summary populations rows) =
      layerPlainPrunedMatrixCoefficient summary populations rows := by
  rw [layer_numeric_plain_composition_coefficient_exact]
  change (layerPlainSourceTagListing.elements.map (fun tag =>
    layerPlainFourRowCoefficient (populations tag) (layerNumericCohortSourceData summary tag.fst).fst
      tag.snd.fst (layerNumericCohortSourceData summary tag.fst).snd
      (layerPlainPrunedMatrixExtend summary populations rows tag))).prod = _
  apply congrArg List.prod
  apply List.map_congr_left
  intro tag _
  exact layer_plain_pruned_row_coefficient _ _ _ _ (rows tag)

theorem layer_plain_matrix_nonzero_cell_support (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (rows : LayerPlainCompositionRows populations)
    (nonzero : layerNumericPlainCompositionCoefficient summary populations rows ≠ 0) :
    LayerPlainMatrixCellSupport summary populations rows := by
  intro tag cell absent
  rw [layer_numeric_plain_composition_coefficient_exact] at nonzero
  exact layer_plain_production_cell_count_zero summary populations
    (fun tag cell => ((rows tag).val cell).val) nonzero tag cell absent

/-- Simultaneous source-class shortening for the whole numerical
transition. The continuation may depend on all rows jointly. -/
theorem layer_plain_pruned_matrix_weighted_sum (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (value : LayerPlainCompositionRows populations → Int) :
    ((layerPlainCompositionRowsListing populations).elements.map (fun rows =>
      (layerNumericPlainCompositionCoefficient summary populations rows : Int) * value rows)).sum =
    ((layerPlainPrunedMatrixRowsListing summary populations).elements.map (fun rows =>
      (layerPlainPrunedMatrixCoefficient summary populations rows : Int) *
        value (layerPlainPrunedMatrixExtend summary populations rows))).sum := by
  classical
  let source := layerPlainPrunedMatrixRowsListing summary populations
  let target := subtypeListing (layerPlainCompositionRowsListing populations)
    (LayerPlainMatrixCellSupport summary populations)
  let weight := fun rows : LayerPlainCompositionRows populations =>
    (layerNumericPlainCompositionCoefficient summary populations rows : Int) * value rows
  have restricted :
      (target.elements.map (fun rows => weight rows.val)).sum =
        ((layerPlainCompositionRowsListing populations).elements.map weight).sum := by
    rw [weighted_subtype_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    by_cases support : LayerPlainMatrixCellSupport summary populations rows
    · rw [if_pos support]
    · rw [if_neg support]
      have zero : layerNumericPlainCompositionCoefficient summary populations rows = 0 := by
        apply Classical.byContradiction
        intro nonzero
        exact support (layer_plain_matrix_nonzero_cell_support summary populations rows nonzero)
      simp only [weight, zero, Int.natCast_zero, Int.zero_mul]
  have reindexed := weighted_sum_relabel_integer source target
    (layerPlainPrunedMatrixLabels summary populations)
    (fun rows => (layerPlainPrunedMatrixCoefficient summary populations rows : Int) *
      value (layerPlainPrunedMatrixExtend summary populations rows))
    (fun rows => weight rows.val) (by
      intro rows
      dsimp only [weight, layerPlainPrunedMatrixLabels]
      rw [layer_plain_pruned_matrix_coefficient])
  exact restricted.symm.trans reindexed.symm

end ReducibleFlow.Formal


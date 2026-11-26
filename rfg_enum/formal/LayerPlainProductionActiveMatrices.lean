module
public import LayerPlainProductionActiveRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerPlainProductionActiveSource :=
  {tag : LayerPlainSourceTag // layerPlainProductionActiveTag tag = true}

def layerPlainProductionActiveSourceListing : FiniteListing LayerPlainProductionActiveSource where
  elements := (layerPlainSourceTagListing.elements.filter layerPlainProductionActiveTag).attach.map
    (fun tag => ⟨tag.val, (List.mem_filter.mp tag.property).2⟩)
  nodup := by
    let filtered := layerPlainSourceTagListing.elements.filter layerPlainProductionActiveTag
    have clean : filtered.Nodup := layerPlainSourceTagListing.nodup.filter _
    have attached : filtered.attach.Nodup := by
      have mapped : (filtered.attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact clean
      exact List.Pairwise.of_map Subtype.val
        (fun first second different same => different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun tag : LayerPlainProductionActiveSource => tag.val) same)
  complete tag := by
    have member := List.mem_filter.mpr ⟨layerPlainSourceTagListing.complete tag.val, tag.property⟩
    exact List.mem_map.mpr ⟨⟨tag.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem layer_plain_active_source_listing_length :
    layerPlainProductionActiveSourceListing.elements.length = 4 := rfl

abbrev LayerPlainProductionActiveRows (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) :=
  ∀ tag : LayerPlainProductionActiveSource, LayerPlainPrunedRow (populations tag.val)
    (layerNumericCohortSourceData summary tag.val.fst).fst tag.val.snd.fst
    (layerNumericCohortSourceData summary tag.val.fst).snd

/-- The compiler enumerates only four row fibers. Omitted rows are
filled deterministically, not solved or filtered after enumeration. -/
def layerPlainProductionActiveRowsListing (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) :
    FiniteListing (LayerPlainProductionActiveRows summary populations) :=
  computablePiListing layerPlainProductionActiveSourceListing
    (fun tag => numericPopulationRowListing (populations tag.val)
      (layerPlainProductionCellListing (layerNumericCohortSourceData summary tag.val.fst).fst
        tag.val.snd.fst (layerNumericCohortSourceData summary tag.val.fst).snd))
    (fun tag => layerPlainPrunedRowFallback (populations tag.val)
      (layerNumericCohortSourceData summary tag.val.fst).fst tag.val.snd.fst
      (layerNumericCohortSourceData summary tag.val.fst).snd)

def layerPlainProductionActiveRowsRestrict (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat)
    (rows : LayerPlainPrunedMatrixRows summary populations) :
    LayerPlainProductionActiveRows summary populations := fun tag => rows tag.val

def layerPlainProductionActiveRowsExtend (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat)
    (rows : LayerPlainProductionActiveRows summary populations) :
    LayerPlainPrunedMatrixRows summary populations := fun tag =>
  if active : layerPlainProductionActiveTag tag = true then rows ⟨tag, active⟩
  else layerPlainPrunedRowFallback (populations tag)
    (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
    (layerNumericCohortSourceData summary tag.fst).snd

theorem layer_plain_active_rows_restrict_extend (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat)
    (rows : LayerPlainProductionActiveRows summary populations) :
    layerPlainProductionActiveRowsRestrict summary populations
      (layerPlainProductionActiveRowsExtend summary populations rows) = rows := by
  funext tag
  simp only [layerPlainProductionActiveRowsRestrict, layerPlainProductionActiveRowsExtend,
    dif_pos tag.property]

theorem layer_plain_active_rows_extend_restrict (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (rows : LayerPlainPrunedMatrixRows summary populations) :
    layerPlainProductionActiveRowsExtend summary populations
      (layerPlainProductionActiveRowsRestrict summary populations rows) = rows := by
  funext tag
  by_cases active : layerPlainProductionActiveTag tag = true
  · simp only [layerPlainProductionActiveRowsExtend, dif_pos active, layerPlainProductionActiveRowsRestrict]
  · simp only [layerPlainProductionActiveRowsExtend, dif_neg active]
    exact (layer_plain_pruned_inactive_unique summary populations guard tag
      (Bool.eq_false_iff.mpr active) (rows tag)).symm

def layerPlainProductionActiveRowsLabels (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations) :
    LabelIso (LayerPlainPrunedMatrixRows summary populations)
      (LayerPlainProductionActiveRows summary populations) where
  forward := layerPlainProductionActiveRowsRestrict summary populations
  backward := layerPlainProductionActiveRowsExtend summary populations
  left_inverse := layer_plain_active_rows_extend_restrict summary populations guard
  right_inverse := layer_plain_active_rows_restrict_extend summary populations

def layerPlainProductionActiveRowsCoefficient (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat)
    (rows : LayerPlainProductionActiveRows summary populations) : Nat :=
  (layerPlainProductionActiveSourceListing.elements.map (fun tag =>
    layerPlainPrunedRowCoefficient (populations tag.val)
      (layerNumericCohortSourceData summary tag.val.fst).fst tag.val.snd.fst
      (layerNumericCohortSourceData summary tag.val.fst).snd (rows tag))).prod

theorem layer_plain_pruned_matrix_active_coefficient (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (rows : LayerPlainPrunedMatrixRows summary populations) :
    layerPlainPrunedMatrixCoefficient summary populations rows =
      layerPlainProductionActiveRowsCoefficient summary populations
        (layerPlainProductionActiveRowsRestrict summary populations rows) := by
  let factor := fun tag : LayerPlainSourceTag =>
    layerPlainPrunedRowCoefficient (populations tag)
      (layerNumericCohortSourceData summary tag.fst).fst tag.snd.fst
      (layerNumericCohortSourceData summary tag.fst).snd (rows tag)
  let identity : LabelIso LayerPlainProductionActiveSource LayerPlainProductionActiveSource :=
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  have relabeled := weighted_product_relabel layerPlainProductionActiveSourceListing
    (subtypeListing layerPlainSourceTagListing (fun tag => layerPlainProductionActiveTag tag = true))
    identity (fun tag => factor tag.val) (fun tag => factor tag.val) (fun _ => rfl)
  rw [weighted_subtype_product] at relabeled
  have reduced :
      (layerPlainSourceTagListing.elements.map factor).prod =
        (layerPlainSourceTagListing.elements.map
          (fun tag => if layerPlainProductionActiveTag tag = true then factor tag else 1)).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro tag _
    by_cases active : layerPlainProductionActiveTag tag = true
    · rw [if_pos active]
    · rw [if_neg active]
      exact layer_plain_pruned_inactive_coefficient summary populations guard tag
        (Bool.eq_false_iff.mpr active) (rows tag)
  exact reduced.trans relabeled.symm

/-- Exact elimination in an arbitrary joint continuation sum. The
continuation need not be a row product or a function of marginal counts. -/
theorem layer_plain_active_rows_sum (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (value : LayerPlainPrunedMatrixRows summary populations → Int) :
    ((layerPlainPrunedMatrixRowsListing summary populations).elements.map value).sum =
      ((layerPlainProductionActiveRowsListing summary populations).elements.map
        (fun rows => value (layerPlainProductionActiveRowsExtend summary populations rows))).sum := by
  exact weighted_sum_relabel_integer (layerPlainPrunedMatrixRowsListing summary populations)
    (layerPlainProductionActiveRowsListing summary populations)
    (layerPlainProductionActiveRowsLabels summary populations guard) value
    (fun rows => value (layerPlainProductionActiveRowsExtend summary populations rows))
    (fun rows => congrArg value (layer_plain_active_rows_extend_restrict summary populations guard rows).symm)

theorem layer_plain_active_rows_weighted_sum (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (value : LayerPlainPrunedMatrixRows summary populations → Int) :
    ((layerPlainPrunedMatrixRowsListing summary populations).elements.map (fun rows =>
      (layerPlainPrunedMatrixCoefficient summary populations rows : Int) * value rows)).sum =
      ((layerPlainProductionActiveRowsListing summary populations).elements.map (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary populations rows : Int) *
          value (layerPlainProductionActiveRowsExtend summary populations rows))).sum := by
  have reindexed := layer_plain_active_rows_sum summary populations guard (fun rows =>
    (layerPlainPrunedMatrixCoefficient summary populations rows : Int) * value rows)
  refine reindexed.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows _
  rw [layer_plain_pruned_matrix_active_coefficient summary populations guard,
    layer_plain_active_rows_restrict_extend]

/-- Composition support pruning and singleton source elimination are
both applied to the original all-row sum. -/
theorem layer_plain_composition_active_weighted_sum (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (guard : LayerNumericPlainSourceGuard populations)
    (value : LayerPlainCompositionRows populations → Int) :
    ((layerPlainCompositionRowsListing populations).elements.map (fun rows =>
      (layerNumericPlainCompositionCoefficient summary populations rows : Int) * value rows)).sum =
      ((layerPlainProductionActiveRowsListing summary populations).elements.map (fun rows =>
        (layerPlainProductionActiveRowsCoefficient summary populations rows : Int) *
          value (layerPlainPrunedMatrixExtend summary populations
            (layerPlainProductionActiveRowsExtend summary populations rows)))).sum := by
  exact (layer_plain_pruned_matrix_weighted_sum summary populations value).trans
    (layer_plain_active_rows_weighted_sum summary populations guard
      (fun rows => value (layerPlainPrunedMatrixExtend summary populations rows)))

end ReducibleFlow.Formal


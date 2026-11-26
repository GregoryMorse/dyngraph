module
public import LayerPlainCompositionCompiler
public import ForestMassBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- A selected source was unplaced, and unplaced/virtual-return
sources have zero old physical degree. No sample label is retained. -/
def LayerNumericPlainSourceGuard (populations : LayerPlainSourceTag → Nat) : Prop :=
  (∀ tag, 0 < populations tag → tag.snd.snd = true → tag.fst.fst = .unplaced) ∧
  (∀ tag, 0 < populations tag → tag.fst.fst = .unplaced ∨ tag.fst.snd = true → tag.snd.fst = false)

/-- Numerical successor support: fresh/idle frees and the virtual
return never have a positive physical emission class. -/
def LayerNumericPlainPopulationGuard (populations : LayerPlainMergedSourceTag → Nat) : Prop :=
  ∀ tag, 0 < populations tag →
    tag.fst.fst = .unplaced ∨ tag.fst.fst = .previous ∨ tag.fst.snd = true → tag.snd = false

theorem layer_numeric_plain_matrix_row_nonzero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) (tag : LayerPlainSourceTag) :
    layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag) ≠ 0 := by
  intro zero
  apply supported
  unfold layerNumericPlainRawMatrixWeight
  exact list_product_zero_member (List.mem_map.mpr ⟨tag, layerPlainSourceTagListing.complete tag, zero⟩)

theorem layer_numeric_plain_matrix_count_population (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (cell : Bool × Bool) : counts tag cell ≤ populations tag := by
  have bound : counts tag cell ≤ (layerOutgoingCellClasses.elements.map (counts tag)).sum :=
    nat_member_le_list_sum (List.mem_map.mpr ⟨cell, layerOutgoingCellClasses.complete cell, rfl⟩)
  rw [layer_numeric_plain_raw_weight_supported_rows summary populations counts supported tag] at bound
  exact bound

theorem layer_numeric_plain_matrix_cell_nonzero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (cell : Bool × Bool) (positive : 0 < counts tag cell) :
    layerNumericPlainClassCellCoefficient summary tag cell ≠ 0 := by
  intro zero
  apply layer_numeric_plain_matrix_row_nonzero summary populations counts supported tag
  unfold layerNumericPlainClassRowCoefficient
  have factor : layerNumericPlainClassCellCoefficient summary tag cell ^ counts tag cell = 0 := by
    rw [zero]
    exact Nat.zero_pow (by omega)
  have product : (layerOutgoingCellClasses.elements.map (fun item =>
      layerNumericPlainClassCellCoefficient summary tag item ^ counts tag item)).prod = 0 :=
    list_product_zero_member (List.mem_map.mpr ⟨cell, layerOutgoingCellClasses.complete cell, factor⟩)
  rw [product, Nat.mul_zero]

theorem layer_numeric_plain_idle_cell (summary : LayerPlainRegimeSummary) (tag : LayerPlainSourceTag)
    (cell : Bool × Bool) (idle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true)
    (oldZero : tag.snd.fst = false)
    (nonzero : layerNumericPlainClassCellCoefficient summary tag cell ≠ 0) :
    cell = (false, false) := by
  have data : layerNumericCohortSourceData summary tag.fst = (0, false) := by
    rcases idle with unplaced | virtual
    · cases marked : tag.fst.snd <;> simp [layerNumericCohortSourceData, marked, unplaced]
    · simp [layerNumericCohortSourceData, virtual]
  have coefficient : layerNumericPlainClassCellCoefficient summary tag cell =
      layerNumericPlainCellCoefficient 0 false false cell := by
    simp [layerNumericPlainClassCellCoefficient, data, oldZero]
  rw [coefficient] at nonzero
  rcases cell with ⟨degree, returns⟩
  cases degree <;> cases returns <;> simp_all [layerNumericPlainCellCoefficient]

/-- Support is checked before cancellation: every positive matrix count
comes from a nonzero technology cell and a positive source population. -/
theorem layer_numeric_plain_guarded_cell (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (cell : Bool × Bool) (positive : 0 < counts tag cell)
    (idle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true) :
    cell = (false, false) := by
  have bounded := layer_numeric_plain_matrix_count_population summary populations counts supported tag cell
  have sourcePositive : 0 < populations tag := by omega
  exact layer_numeric_plain_idle_cell summary tag cell idle (guard.2 tag sourcePositive idle)
    (layer_numeric_plain_matrix_cell_nonzero summary populations counts supported tag cell positive)

theorem layer_numeric_plain_merged_guard_zero (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (target : LayerPlainMergedSourceTag)
    (idle : target.fst.fst = .unplaced ∨ target.fst.fst = .previous ∨ target.fst.snd = true)
    (positiveBit : target.snd = true) :
    layerNumericPlainRawPopulationPushforward counts target = 0 := by
  have each : ∀ tag cell, layerNumericPlainMergedSourceTag tag cell = target → counts tag cell = 0 := by
    intro tag cell same
    by_cases zero : counts tag cell = 0
    · exact zero
    · have positive : 0 < counts tag cell := by omega
      have bounded := layer_numeric_plain_matrix_count_population summary populations counts supported tag cell
      have sourcePositive : 0 < populations tag := by omega
      have sourceIdle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true := by
        rw [← same] at idle
        change (if tag.snd.snd then LayerPlacementCohort.previous else if tag.fst.fst = LayerPlacementCohort.unplaced then LayerPlacementCohort.unplaced else LayerPlacementCohort.older) = LayerPlacementCohort.unplaced ∨
          (if tag.snd.snd then LayerPlacementCohort.previous else if tag.fst.fst = LayerPlacementCohort.unplaced then LayerPlacementCohort.unplaced else LayerPlacementCohort.older) = LayerPlacementCohort.previous ∨
          tag.fst.snd = true at idle
        by_cases chosen : tag.snd.snd = true
        · exact Or.inl (guard.1 tag sourcePositive chosen)
        · by_cases unplaced : tag.fst.fst = .unplaced
          · exact Or.inl unplaced
          · simp [chosen, unplaced] at idle
            exact Or.inr idle
      have empty := layer_numeric_plain_guarded_cell summary populations counts guard supported tag cell positive sourceIdle
      have bit := congrArg Prod.snd same
      change cell.fst = target.snd at bit
      rw [empty, positiveBit] at bit
      cases bit
  unfold layerNumericPlainRawPopulationPushforward
  calc
    _ = (layerPlainSourceTagListing.elements.map (fun _ => (0 : Nat))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro tag _
      calc
        _ = (layerOutgoingCellClasses.elements.map (fun _ => (0 : Nat))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro cell _
          by_cases same : layerNumericPlainMergedSourceTag tag cell = target
          · rw [if_pos same, each tag cell same]
          · rw [if_neg same]
        _ = 0 := sum_map_zero_weights _
    _ = 0 := sum_map_zero_weights _

theorem layer_numeric_plain_successor_population_guard (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) :
    LayerNumericPlainPopulationGuard (layerNumericPlainRawPopulationPushforward counts) := by
  intro tag positive idle
  cases bit : tag.snd with
  | false => rfl
  | true =>
    have zero := layer_numeric_plain_merged_guard_zero summary populations counts guard supported tag idle bit
    omega

end ReducibleFlow.Formal


module
public import LayerPlainProductionSuccessorClasses
public import LayerPlainPrunedMatrices
public import WeightedTagBits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- The deterministic zero-emission, zero-return row. -/
def layerPlainIdentityCounts (population : Nat) (cell : Bool × Bool) : Nat :=
  if cell = (false, false) then population else 0

theorem layer_plain_zero_source_row_coefficient (summary : LayerPlainRegimeSummary)
    (tag : LayerPlainSourceTag) :
    layerNumericPlainClassRowCoefficient summary tag 0 (fun _ => 0) = 1 := by
  simp [layerNumericPlainClassRowCoefficient, numericColorPopulationCoefficient,
    layerOutgoingCellClasses, productListing, listProduct, boolListing, Factorial]

theorem layer_plain_idle_source_data (summary : LayerPlainRegimeSummary)
    (tag : LayerPlainSourceTag) (idle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true) :
    layerNumericCohortSourceData summary tag.fst = (0, false) := by
  rcases idle with unplaced | virtual
  · cases marked : tag.fst.snd <;> simp [layerNumericCohortSourceData, marked, unplaced]
  · simp [layerNumericCohortSourceData, virtual]

theorem layer_plain_idle_identity_coefficient (summary : LayerPlainRegimeSummary)
    (tag : LayerPlainSourceTag) (population : Nat)
    (idle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true) (oldZero : tag.snd.fst = false) :
    layerNumericPlainClassRowCoefficient summary tag population
      (layerPlainIdentityCounts population) = 1 := by
  have data := layer_plain_idle_source_data summary tag idle
  simp only [layerNumericPlainClassRowCoefficient]
  simp [numericColorPopulationCoefficient,
    layerPlainIdentityCounts, layerOutgoingCellClasses, productListing, listProduct,
    boolListing, layerNumericPlainClassCellCoefficient, data, oldZero,
    layerNumericPlainCellCoefficient, Factorial]
  exact Nat.div_self (factorial_positive population)

theorem layer_plain_supported_zero_population_counts (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (zero : populations tag = 0) :
    counts tag = fun _ => 0 := by
  funext cell
  have bound := layer_numeric_plain_matrix_count_population summary populations counts supported tag cell
  rw [zero] at bound
  omega

theorem layer_plain_supported_zero_population_factor (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (zero : populations tag = 0) :
    layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag) = 1 := by
  rw [layer_plain_supported_zero_population_counts summary populations counts supported tag zero, zero]
  exact layer_plain_zero_source_row_coefficient summary tag

theorem layer_plain_supported_idle_counts (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (idle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true) :
    counts tag = layerPlainIdentityCounts (populations tag) := by
  rcases tag with ⟨⟨cohort, marked⟩, ⟨oldPositive, selected⟩⟩
  funext cell
  by_cases same : cell = (false, false)
  · subst cell
    unfold layerPlainIdentityCounts
    rw [if_pos rfl]
    exact layer_plain_guarded_matrix_idle_row summary populations counts guard supported
      cohort marked oldPositive selected idle
  · simpa only [layerPlainIdentityCounts, if_neg same] using
      layer_plain_guarded_matrix_idle_wrong_cell_zero summary populations counts guard supported
        cohort marked oldPositive selected idle cell same

/-- Empty old-positive idle classes are units as well: no positivity
assumption is hidden in the identity-row elimination. -/
theorem layer_plain_supported_idle_factor (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (idle : tag.fst.fst = .unplaced ∨ tag.fst.snd = true) :
    layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag) = 1 := by
  by_cases zero : populations tag = 0
  · exact layer_plain_supported_zero_population_factor summary populations counts supported tag zero
  · have positive : 0 < populations tag := by omega
    rw [layer_plain_supported_idle_counts summary populations counts guard supported tag idle]
    exact layer_plain_idle_identity_coefficient summary tag (populations tag) idle
      (guard.2 tag positive idle)

/-- Only unselected previous/older physical sources have a nontrivial
outgoing row. This is a computable four-tag alphabet, not a support oracle. -/
def layerPlainProductionActiveTag : LayerPlainSourceTag → Bool
  | ((.unplaced, _), _) => false
  | ((_, true), _) => false
  | ((_, false), (_, true)) => false
  | _ => true

theorem layer_plain_inactive_source_cases (tag : LayerPlainSourceTag)
    (inactive : layerPlainProductionActiveTag tag = false) :
    (tag.fst.fst = .unplaced ∨ tag.fst.snd = true) ∨
      (tag.snd.snd = true ∧ tag.fst.fst ≠ .unplaced) := by
  rcases tag with ⟨⟨cohort, marked⟩, ⟨oldPositive, selected⟩⟩
  cases cohort <;> cases marked <;> cases selected <;>
    simp_all [layerPlainProductionActiveTag]

theorem layer_plain_selected_placed_population_zero (populations : LayerPlainSourceTag → Nat)
    (guard : LayerNumericPlainSourceGuard populations) (tag : LayerPlainSourceTag)
    (selected : tag.snd.snd = true) (placed : tag.fst.fst ≠ .unplaced) :
    populations tag = 0 := by
  by_cases zero : populations tag = 0
  · exact zero
  · have positive : 0 < populations tag := by omega
    exact False.elim (placed (guard.1 tag positive selected))

theorem layer_plain_supported_inactive_factor (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0)
    (tag : LayerPlainSourceTag) (inactive : layerPlainProductionActiveTag tag = false) :
    layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag) = 1 := by
  rcases layer_plain_inactive_source_cases tag inactive with idle | selected
  · exact layer_plain_supported_idle_factor summary populations counts guard supported tag idle
  · exact layer_plain_supported_zero_population_factor summary populations counts supported tag
      (layer_plain_selected_placed_population_zero populations guard tag selected.1 selected.2)

/-- Exactly four physical row tags survive; zero-population rows remain
legal but have their proved unit weight. -/
theorem layer_plain_active_source_tags :
    layerPlainSourceTagListing.elements.filter layerPlainProductionActiveTag =
      [((.previous, false), (false, false)), ((.previous, false), (true, false)),
       ((.older, false), (false, false)), ((.older, false), (true, false))] := rfl

def layerPlainProductionActiveWeight (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat) : Nat :=
  ((layerPlainSourceTagListing.elements.filter layerPlainProductionActiveTag).map
    (fun tag => layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag))).prod

/-- Unit-row removal in the exact all-source matrix coefficient. -/
theorem layer_plain_supported_active_weight (summary : LayerPlainRegimeSummary)
    (populations : LayerPlainSourceTag → Nat) (counts : LayerPlainSourceTag → Bool × Bool → Nat)
    (guard : LayerNumericPlainSourceGuard populations)
    (supported : layerNumericPlainRawMatrixWeight summary populations counts ≠ 0) :
    layerNumericPlainRawMatrixWeight summary populations counts =
      layerPlainProductionActiveWeight summary populations counts := by
  unfold layerNumericPlainRawMatrixWeight layerPlainProductionActiveWeight
  have filtered := filtered_weighted_product layerPlainSourceTagListing.elements
    (fun tag => layerPlainProductionActiveTag tag = true)
    (fun tag => layerNumericPlainClassRowCoefficient summary tag (populations tag) (counts tag))
  simp only [Bool.decide_eq_true] at filtered
  rw [filtered]
  apply congrArg List.prod
  apply List.map_congr_left
  intro tag _
  by_cases active : layerPlainProductionActiveTag tag = true
  · rw [if_pos active]
  · rw [if_neg active]
    exact layer_plain_supported_inactive_factor summary populations counts guard supported tag
      (Bool.eq_false_iff.mpr active)

end ReducibleFlow.Formal


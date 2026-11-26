module
public import LayerPlainProductionCells
public import NumericPopulationCompositions
public import WeightedSelectionSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev LayerPlainProductionCell (targets : Nat) (oldClass eligible : Bool) :=
  {cell : Bool × Bool // layerNumericPlainCellCoefficient targets oldClass eligible cell ≠ 0}

/-- Computable duplicate-free listing in exactly the production cell order. -/
def layerPlainProductionCellListing (targets : Nat) (oldClass eligible : Bool) :
    FiniteListing (LayerPlainProductionCell targets oldClass eligible) where
  elements := (layerPlainProductionCells targets oldClass eligible).attach.map (fun cell =>
    ⟨cell.val, (layer_plain_production_cells_support targets oldClass eligible cell.val).mp cell.property⟩)
  nodup := by
    have attached : (layerPlainProductionCells targets oldClass eligible).attach.Nodup := by
      have mapped : ((layerPlainProductionCells targets oldClass eligible).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact layer_plain_production_cells_nodup targets oldClass eligible
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun cell : LayerPlainProductionCell targets oldClass eligible => cell.val) same)
  complete cell := by
    have member := (layer_plain_production_cells_support targets oldClass eligible cell.val).mpr cell.property
    exact List.mem_map.mpr ⟨⟨cell.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem layer_plain_production_cell_listing_values (targets : Nat) (oldClass eligible : Bool) :
    (layerPlainProductionCellListing targets oldClass eligible).elements.map Subtype.val =
      layerPlainProductionCells targets oldClass eligible := by
  simp only [layerPlainProductionCellListing, List.map_map]
  exact List.attach_map_subtype_val _

theorem layer_plain_production_cell_listing_map {A : Type} (targets : Nat) (oldClass eligible : Bool)
    (weight : Bool × Bool → A) :
    (layerPlainProductionCellListing targets oldClass eligible).elements.map (fun cell => weight cell.val) =
      (layerPlainProductionCells targets oldClass eligible).map weight := by
  rw [← layer_plain_production_cell_listing_values targets oldClass eligible, List.map_map]
  rfl

/-- Zero padding preserves the total even when the production order
differs from the fixed four-cell order. -/
theorem layer_plain_pruned_parts_sum (targets : Nat) (oldClass eligible : Bool)
    (counts : Bool × Bool → Nat)
    (zero : ∀ cell, cell ∉ layerPlainProductionCells targets oldClass eligible → counts cell = 0) :
    (layerOutgoingCellClasses.elements.map counts).sum =
      ((layerPlainProductionCells targets oldClass eligible).map counts).sum := by
  have ff := zero (false, false)
  have ft := zero (false, true)
  have tf := zero (true, false)
  have tt := zero (true, true)
  cases targets <;> cases oldClass <;> cases eligible <;>
    simp [layerPlainProductionCells] at ff ft tf tt <;>
    simp [layerPlainProductionCells, layerOutgoingCellClasses, productListing, listProduct, boolListing,
      ff, ft, tf, tt, Nat.add_comm, Nat.add_left_comm]

/-- Omitted factorial factors are 0! = 1, so the exact multinomial
denominator is unchanged, not merely proportional. -/
theorem layer_plain_pruned_factorial_product (targets : Nat) (oldClass eligible : Bool)
    (counts : Bool × Bool → Nat)
    (zero : ∀ cell, cell ∉ layerPlainProductionCells targets oldClass eligible → counts cell = 0) :
    (layerOutgoingCellClasses.elements.map (fun cell => Factorial (counts cell))).prod =
      ((layerPlainProductionCells targets oldClass eligible).map (fun cell => Factorial (counts cell))).prod := by
  have ff := zero (false, false)
  have ft := zero (false, true)
  have tf := zero (true, false)
  have tt := zero (true, true)
  cases targets <;> cases oldClass <;> cases eligible <;>
    simp [layerPlainProductionCells] at ff ft tf tt <;>
    simp [layerPlainProductionCells, layerOutgoingCellClasses, productListing, listProduct, boolListing,
      ff, ft, tf, tt, Factorial, Nat.mul_comm, Nat.mul_left_comm]

theorem layer_plain_pruned_cell_power_product (targets : Nat) (oldClass eligible : Bool)
    (counts : Bool × Bool → Nat)
    (zero : ∀ cell, cell ∉ layerPlainProductionCells targets oldClass eligible → counts cell = 0) :
    (layerOutgoingCellClasses.elements.map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell ^ counts cell)).prod =
    ((layerPlainProductionCells targets oldClass eligible).map (fun cell =>
      layerNumericPlainCellCoefficient targets oldClass eligible cell ^ counts cell)).prod := by
  have ff := zero (false, false)
  have ft := zero (false, true)
  have tf := zero (true, false)
  have tt := zero (true, true)
  cases targets <;> cases oldClass <;> cases eligible <;>
    simp [layerPlainProductionCells] at ff ft tf tt <;>
    simp [layerPlainProductionCells, layerOutgoingCellClasses, productListing, listProduct, boolListing,
      ff, ft, tf, tt, Nat.mul_comm, Nat.mul_left_comm]

abbrev LayerPlainPrunedRow (total targets : Nat) (oldClass eligible : Bool) :=
  NumericPopulationRow total (layerPlainProductionCellListing targets oldClass eligible)

def LayerPlainFourRowSupport (targets : Nat) (oldClass eligible : Bool) {total : Nat}
    (row : NumericPopulationRow total layerOutgoingCellClasses) : Prop :=
  ∀ cell, cell ∉ layerPlainProductionCells targets oldClass eligible → (row.val cell).val = 0

abbrev LayerPlainSupportedFourRow (total targets : Nat) (oldClass eligible : Bool) :=
  {row : NumericPopulationRow total layerOutgoingCellClasses //
    LayerPlainFourRowSupport targets oldClass eligible row}

/-- Padding is executable. Membership decides the count; no choice of
a finite labeled representative is used in the returned data. -/
def layerPlainPrunedVector (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) : NumericPopulationVector total (Bool × Bool) :=
  fun cell => if hit : cell ∈ layerPlainProductionCells targets oldClass eligible then
    row.val ⟨cell, (layer_plain_production_cells_support targets oldClass eligible cell).mp hit⟩
  else ⟨0, Nat.zero_lt_succ total⟩

theorem layer_plain_pruned_vector_at (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible)
    (cell : LayerPlainProductionCell targets oldClass eligible) :
    layerPlainPrunedVector total targets oldClass eligible row cell.val = row.val cell := by
  have hit := (layer_plain_production_cells_support targets oldClass eligible cell.val).mpr cell.property
  simp only [layerPlainPrunedVector, dif_pos hit]

theorem layer_plain_pruned_vector_zero (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) (cell : Bool × Bool)
    (absent : cell ∉ layerPlainProductionCells targets oldClass eligible) :
    (layerPlainPrunedVector total targets oldClass eligible row cell).val = 0 := by
  simp only [layerPlainPrunedVector, dif_neg absent]

def layerPlainPrunedRowExtend (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) :
    LayerPlainSupportedFourRow total targets oldClass eligible :=
  ⟨⟨layerPlainPrunedVector total targets oldClass eligible row, by
    rw [layer_plain_pruned_parts_sum targets oldClass eligible _
      (layer_plain_pruned_vector_zero total targets oldClass eligible row)]
    rw [← layer_plain_production_cell_listing_map targets oldClass eligible]
    simp only [layer_plain_pruned_vector_at]
    exact row.property⟩, layer_plain_pruned_vector_zero total targets oldClass eligible row⟩

def layerPlainPrunedRowRestrict (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainSupportedFourRow total targets oldClass eligible) :
    LayerPlainPrunedRow total targets oldClass eligible :=
  ⟨fun cell => row.val.val cell.val, by
    change ((layerPlainProductionCellListing targets oldClass eligible).elements.map
      (fun cell => (row.val.val cell.val).val)).sum = total
    rw [layer_plain_production_cell_listing_map targets oldClass eligible
      (fun cell => (row.val.val cell).val)]
    rw [← layer_plain_pruned_parts_sum targets oldClass eligible _ row.property]
    exact row.val.property⟩

theorem layer_plain_pruned_row_restrict_extend (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) :
    layerPlainPrunedRowRestrict total targets oldClass eligible
      (layerPlainPrunedRowExtend total targets oldClass eligible row) = row := by
  apply Subtype.ext
  funext cell
  exact layer_plain_pruned_vector_at total targets oldClass eligible row cell

theorem layer_plain_pruned_row_extend_restrict (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainSupportedFourRow total targets oldClass eligible) :
    layerPlainPrunedRowExtend total targets oldClass eligible
      (layerPlainPrunedRowRestrict total targets oldClass eligible row) = row := by
  apply Subtype.ext
  apply Subtype.ext
  funext cell
  apply Fin.ext
  by_cases hit : cell ∈ layerPlainProductionCells targets oldClass eligible
  · simp only [layerPlainPrunedRowExtend, layerPlainPrunedVector, dif_pos hit, layerPlainPrunedRowRestrict]
  · simp only [layerPlainPrunedRowExtend, layerPlainPrunedVector, dif_neg hit]
    exact (row.property cell hit).symm

/-- Literal variable-alphabet/full-supported-composition bijection. -/
def layerPlainPrunedRowLabels (total targets : Nat) (oldClass eligible : Bool) :
    LabelIso (LayerPlainPrunedRow total targets oldClass eligible)
      (LayerPlainSupportedFourRow total targets oldClass eligible) where
  forward := layerPlainPrunedRowExtend total targets oldClass eligible
  backward := layerPlainPrunedRowRestrict total targets oldClass eligible
  left_inverse := layer_plain_pruned_row_restrict_extend total targets oldClass eligible
  right_inverse := layer_plain_pruned_row_extend_restrict total targets oldClass eligible

/-- The runtime binomial loop has exactly the full row coefficient,
including every zero-padded boundary case. -/
theorem layer_plain_pruned_row_sequential_weight (total targets : Nat) (oldClass eligible : Bool)
    (row : LayerPlainPrunedRow total targets oldClass eligible) :
    numericSequentialMultinomial total
      (numericPopulationParts total (layerPlainProductionCellListing targets oldClass eligible) row).val =
      numericColorPopulationCoefficient total layerOutgoingCellClasses.elements
        (fun cell => ((layerPlainPrunedRowExtend total targets oldClass eligible row).val.val cell).val) := by
  have weight := numeric_composition_population_weight total
    (layerPlainProductionCellListing targets oldClass eligible)
    (numericPopulationParts total (layerPlainProductionCellListing targets oldClass eligible) row)
  rw [numeric_population_parts_inverse] at weight
  rw [← weight]
  unfold numericColorPopulationCoefficient
  rw [if_pos row.property, if_pos (layerPlainPrunedRowExtend total targets oldClass eligible row).val.property]
  have denominator := layer_plain_pruned_factorial_product targets oldClass eligible
    (fun cell => (layerPlainPrunedVector total targets oldClass eligible row cell).val)
    (layer_plain_pruned_vector_zero total targets oldClass eligible row)
  rw [← layer_plain_production_cell_listing_map targets oldClass eligible] at denominator
  simp only [layer_plain_pruned_vector_at] at denominator
  dsimp only [layerPlainPrunedRowExtend]
  exact congrArg (fun value : Nat => Factorial total / value) denominator.symm

end ReducibleFlow.Formal


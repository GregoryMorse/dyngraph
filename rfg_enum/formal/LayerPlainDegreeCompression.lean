module
public import LayerOutgoingDegreeCells
public import LayerPrefixClassUpdate
public import WeightedPiTagGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {R : Type w}

open Classical

noncomputable local instance (n : Nat) : DecidableEq (Fin (n + 1) × Bool) :=
  Classical.typeDecidableEq _

noncomputable local instance : DecidableEq (Bool × Bool) := Classical.typeDecidableEq _

/-- Plain cells retain the updated positivity bit, not the added degree. -/
noncomputable def layerDegreePlainCell (oldClass : Bool) {n : Nat}
    (cell : Fin (n + 1) × Bool) : Bool × Bool :=
  (oldClass || layerDegreePositiveBit cell.fst.val, cell.snd)

theorem layer_outgoing_degree_plain_tag (targets : FiniteListing V)
    (oldClass eligible : Bool) (row : LayerOutgoingRow V eligible) :
    layerDegreePlainCell oldClass (layerOutgoingDegreeRowTag targets row) =
      layerOutgoingRowTag oldClass row := by
  apply Prod.ext
  · change (oldClass || layerDegreePositiveBit (selectionSize targets.elements row.val.fst)) = _
    rw [layer_degree_positive_bit_selection]
    rfl
  · rfl

theorem layer_outgoing_degree_tag_multiplicity (targets : FiniteListing V)
    (eligible : Bool) (cell : Fin (targets.elements.length + 1) × Bool) :
    ((layerOutgoingRowListing targets eligible).elements.map (fun row =>
      if layerOutgoingDegreeRowTag targets row = cell then (1 : Int) else 0)).sum =
        (layerOutgoingDegreeCoefficient targets eligible cell : Int) := by
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  change (selectionSize (layerOutgoingRowListing targets eligible).elements
    (fun row => layerOutgoingDegreeRowTag targets row = cell) : Int) = _
  rw [← selection_size_listing]
  have count := layer_outgoing_degree_row_tag_count targets eligible cell
  rw [cardinality_from_listing _ (tagFiberListing (layerOutgoingRowListing targets eligible)
    (layerOutgoingDegreeRowTag targets) cell)] at count
  exact congrArg (fun n : Nat => (n : Int)) count

/-- Collapsing degree increments gives exactly the displayed plain
cell coefficients, including the empty target set and return guard. -/
theorem layer_degree_plain_weighted_sum (targets : FiniteListing V)
    (oldClass eligible : Bool) (value : Bool × Bool → Int) :
    (((productListing (finListing (targets.elements.length + 1)) boolListing).elements.map
      (fun cell => (layerOutgoingDegreeCoefficient targets eligible cell : Int) *
        value (layerDegreePlainCell oldClass cell))).sum) =
      ((layerOutgoingCellClasses.elements.map (fun cell =>
        (layerOutgoingCellCoefficient targets oldClass eligible cell : Int) * value cell)).sum) := by
  have degreeGrouped := weighted_tag_grouping_integer
    (layerOutgoingRowListing targets eligible).elements
    (productListing (finListing (targets.elements.length + 1)) boolListing)
    (layerOutgoingDegreeRowTag targets) (fun _ => (1 : Int))
    (fun cell => value (layerDegreePlainCell oldClass cell))
  simp only [Int.one_mul] at degreeGrouped
  have degreeWeights := congrArg List.sum (List.map_congr_left
    (l := (productListing (finListing (targets.elements.length + 1)) boolListing).elements)
    (fun cell _ => congrArg (fun weight => weight * value (layerDegreePlainCell oldClass cell))
      (layer_outgoing_degree_tag_multiplicity targets eligible cell)))
  have plainGrouped := weighted_tag_grouping_integer
    (layerOutgoingRowListing targets eligible).elements layerOutgoingCellClasses
    (layerOutgoingRowTag oldClass) (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at plainGrouped
  have plainWeights := congrArg List.sum (List.map_congr_left
    (l := layerOutgoingCellClasses.elements) (fun cell _ =>
      congrArg (fun weight => weight * value cell)
        (layer_outgoing_row_tag_multiplicity targets oldClass eligible cell)))
  have sameRows := congrArg List.sum (List.map_congr_left
    (l := (layerOutgoingRowListing targets eligible).elements) (fun row _ =>
      congrArg value (layer_outgoing_degree_plain_tag targets oldClass eligible row)))
  exact (degreeGrouped.trans degreeWeights).symm.trans
    (sameRows.trans (plainGrouped.trans plainWeights))

theorem layer_degree_plain_cell_multiplicity (targets : FiniteListing V)
    (oldClass eligible : Bool) (cell : Bool × Bool) :
    (((productListing (finListing (targets.elements.length + 1)) boolListing).elements.map
      (fun degree => if layerDegreePlainCell oldClass degree = cell then
        (layerOutgoingDegreeCoefficient targets eligible degree : Int) else 0)).sum) =
      (layerOutgoingCellCoefficient targets oldClass eligible cell : Int) := by
  have grouped := layer_degree_plain_weighted_sum targets oldClass eligible
    (fun tag => if tag = cell then (1 : Int) else 0)
  have leftMask : (fun degree : Fin (targets.elements.length + 1) × Bool =>
      (layerOutgoingDegreeCoefficient targets eligible degree : Int) *
        (if layerDegreePlainCell oldClass degree = cell then (1 : Int) else 0)) =
      (fun degree => if layerDegreePlainCell oldClass degree = cell then
        (layerOutgoingDegreeCoefficient targets eligible degree : Int) else 0) := by
    funext degree
    split <;> simp
  have rightMask : (fun tag : Bool × Bool =>
      (layerOutgoingCellCoefficient targets oldClass eligible tag : Int) *
        (if tag = cell then (1 : Int) else 0)) =
      (fun tag => if tag = cell then
        (layerOutgoingCellCoefficient targets oldClass eligible cell : Int) else 0) := by
    funext tag
    split <;> simp_all
  rw [leftMask, rightMask] at grouped
  exact grouped.trans (sum_map_single_integer layerOutgoingCellClasses.nodup cell
    (layerOutgoingCellClasses.complete cell) _)

/-- Simultaneous plain compression allows the continuation to inspect
the entire updated bit vector, not merely one source at a time. -/
theorem layer_degrees_plain_pi_sum (rows : FiniteListing R)
    (vertices : R → Type u) (targets : ∀ row, FiniteListing (vertices row))
    (oldClass eligible : R → Bool)
    (value : (R → Bool × Bool) → Int) :
    ((generalPiListing rows (fun row => productListing
      (finListing ((targets row).elements.length + 1)) boolListing)).elements.map (fun cells =>
        (rows.elements.map (fun row =>
          (layerOutgoingDegreeCoefficient (targets row) (eligible row) (cells row) : Int))).prod *
            value (fun row => layerDegreePlainCell (oldClass row) (cells row)))).sum =
      ((generalPiListing rows (fun _ => layerOutgoingCellClasses)).elements.map (fun cells =>
        (rows.elements.map (fun row =>
          (layerOutgoingCellCoefficient (targets row) (oldClass row) (eligible row) (cells row) : Int))).prod *
            value cells)).sum := by
  have grouped := weighted_pi_tag_grouping_integer rows
    (fun row => productListing (finListing ((targets row).elements.length + 1)) boolListing)
    (fun _ => layerOutgoingCellClasses) (fun row => layerDegreePlainCell (oldClass row))
    (fun row cell => (layerOutgoingDegreeCoefficient (targets row) (eligible row) cell : Int)) value
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro cells _
  apply congrArg (fun weight => weight * value cells)
  apply congrArg List.prod
  apply List.map_congr_left
  intro row _
  exact layer_degree_plain_cell_multiplicity (targets row) (oldClass row) (eligible row) (cells row)

end ReducibleFlow.Formal


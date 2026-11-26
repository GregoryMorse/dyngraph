module
public import LayerOutgoingCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {R : Type w}

open Classical

noncomputable local instance : DecidableEq (Bool × Bool) := Classical.typeDecidableEq _

abbrev LayerOutgoingRow (V : Type u) (eligible : Bool) :=
  {choice : (V → Prop) × Bool // choice.snd = true → eligible = true}

noncomputable def layerOutgoingRowListing (targets : FiniteListing V) (eligible : Bool) :
    FiniteListing (LayerOutgoingRow V eligible) :=
  subtypeListing (productListing (predicateListing targets.elements targets.complete) boolListing) _

noncomputable def layerOutgoingRowTag (oldClass : Bool) {eligible : Bool}
    (choice : LayerOutgoingRow V eligible) : Bool × Bool :=
  (oldClass || decide (∃ v, choice.val.fst v), choice.val.snd)

def layerOutgoingCellClasses : FiniteListing (Bool × Bool) :=
  productListing boolListing boolListing

noncomputable def layerOutgoingRowCellLabels (_targets : FiniteListing V) (oldClass eligible : Bool)
    (cell : Bool × Bool) :
    LabelIso (TagFiber (layerOutgoingRowTag (V := V) oldClass (eligible := eligible)) cell)
      (LayerOutgoingCell V oldClass cell.fst eligible cell.snd) where
  forward := fun choice => ⟨choice.val.val, (congrArg Prod.fst choice.property).symm,
    congrArg Prod.snd choice.property, choice.val.property⟩
  backward := fun choice => ⟨⟨choice.val, choice.property.2.2⟩,
    Prod.ext choice.property.1.symm choice.property.2.1⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def layerOutgoingCellCoefficient (targets : FiniteListing V) (oldClass eligible : Bool)
    (cell : Bool × Bool) : Nat :=
  if cell.snd = true → eligible = true then
    (if oldClass then (if cell.fst then 2 ^ targets.elements.length else 0)
      else (if cell.fst then 2 ^ targets.elements.length - 1 else 1))
  else 0

theorem layer_outgoing_row_tag_count (targets : FiniteListing V) (oldClass eligible : Bool)
    (cell : Bool × Bool) :
    finiteCardinality ⟨tagFiberListing (layerOutgoingRowListing targets eligible)
      (layerOutgoingRowTag oldClass) cell⟩ = layerOutgoingCellCoefficient targets oldClass eligible cell := by
  let labels := layerOutgoingRowCellLabels targets oldClass eligible cell
  rw [cardinality_bijection _ ⟨layerOutgoingCellListing targets oldClass cell.fst eligible cell.snd⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact layer_outgoing_cell_count targets oldClass cell.fst eligible cell.snd

theorem layer_outgoing_row_tag_multiplicity (targets : FiniteListing V) (oldClass eligible : Bool)
    (cell : Bool × Bool) :
    ((layerOutgoingRowListing targets eligible).elements.map (fun row =>
      if layerOutgoingRowTag oldClass row = cell then (1 : Int) else 0)).sum =
        (layerOutgoingCellCoefficient targets oldClass eligible cell : Int) := by
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  change (selectionSize (layerOutgoingRowListing targets eligible).elements
    (fun row => layerOutgoingRowTag oldClass row = cell) : Int) = _
  rw [← selection_size_listing]
  have count := layer_outgoing_row_tag_count targets oldClass eligible cell
  rw [cardinality_from_listing _ (tagFiberListing (layerOutgoingRowListing targets eligible)
    (layerOutgoingRowTag oldClass) cell)] at count
  exact congrArg (fun n : Nat => (n : Int)) count

/-- Exact compressed class update for an actual group of identically
classified free sources. Every row chooses its literal non-return subset
and optional return bit. The coefficient combines the class-assignment
multinomial with the product of the displayed per-cell subset counts.
The future value is arbitrary as a function of the updated population. -/
theorem layer_outgoing_rows_population_sum (rows : FiniteListing R) (targets : FiniteListing V)
    (oldClass eligible : Bool)
    (value : ColorPopulationVector rows (Bool × Bool) → Int) :
    ((generalPiListing rows (fun _ => layerOutgoingRowListing targets eligible)).elements.map (fun choices =>
      value (colorPopulationVector rows (fun row => layerOutgoingRowTag oldClass (choices row))))).sum =
        ((colorPopulationVectorListing rows layerOutgoingCellClasses).elements.map (fun counts =>
          (colorPopulationVectorCoefficient rows layerOutgoingCellClasses counts : Int) *
            ((layerOutgoingCellClasses.elements.map (fun cell =>
              layerOutgoingCellCoefficient targets oldClass eligible cell ^ (counts cell).val)).prod : Int) *
                value counts)).sum := by
  have grouped := weighted_pi_tag_grouping_integer rows
    (fun _ => layerOutgoingRowListing targets eligible) (fun _ => layerOutgoingCellClasses)
    (fun _ => layerOutgoingRowTag oldClass) (fun _ _ => (1 : Int))
    (fun tags => value (colorPopulationVector rows tags))
  simp only [list_product_ones_integer, Int.one_mul] at grouped
  have each : ∀ tags : R → Bool × Bool,
      (rows.elements.map (fun row =>
        ((layerOutgoingRowListing targets eligible).elements.map (fun choice =>
          if layerOutgoingRowTag oldClass choice = tags row then (1 : Int) else 0)).sum)).prod =
        ((layerOutgoingCellClasses.elements.map (fun cell =>
          layerOutgoingCellCoefficient targets oldClass eligible cell ^
            (colorPopulationVector rows tags cell).val)).prod : Int) := by
    intro tags
    calc
      _ = (rows.elements.map (fun row => (layerOutgoingCellCoefficient targets oldClass eligible (tags row) : Int))).prod :=
        congrArg List.prod (List.map_congr_left (fun row _ =>
          layer_outgoing_row_tag_multiplicity targets oldClass eligible (tags row)))
      _ = ((rows.elements.map (fun row => layerOutgoingCellCoefficient targets oldClass eligible (tags row))).prod : Int) :=
        (color_population_product_integer_cast rows.elements (fun row =>
          layerOutgoingCellCoefficient targets oldClass eligible (tags row))).symm
      _ = _ := congrArg (fun n : Nat => (n : Int))
        (color_population_product_by_vector rows layerOutgoingCellClasses tags
          (layerOutgoingCellCoefficient targets oldClass eligible))
  have cells := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing rows (fun _ => layerOutgoingCellClasses)).elements) (fun tags _ =>
      congrArg (fun multiplicity => multiplicity * value (colorPopulationVector rows tags)) (each tags)))
  have populations := color_population_vector_weighted_grouping rows layerOutgoingCellClasses
    (fun counts =>
      ((layerOutgoingCellClasses.elements.map (fun cell =>
        layerOutgoingCellCoefficient targets oldClass eligible cell ^ (counts cell).val)).prod : Int) * value counts)
  simpa only [Int.mul_assoc] using grouped.trans (cells.trans populations)

end ReducibleFlow.Formal


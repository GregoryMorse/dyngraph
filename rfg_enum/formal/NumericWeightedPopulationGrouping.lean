module
public import ComputablePopulationMatrices
public import ColorPopulationWeightedCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

def numericWeightedPopulationRowWeight [DecidableEq I] (total : Nat)
    (classes : FiniteListing I) (coefficient : I → Nat)
    (row : NumericPopulationRow total classes) : Nat :=
  numericSequentialMultinomial total (numericPopulationParts total classes row).val *
    (classes.elements.map (fun i => coefficient i ^ (row.val i).val)).prod

theorem numeric_weighted_population_row_coefficient [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I) (coefficient : I → Nat)
    (row : NumericPopulationRow vertices.elements.length classes) :
    (colorPopulationVectorCoefficient vertices classes row.val : Int) *
        (colorPopulationCellProduct classes vertices coefficient row.val : Int) =
      (numericWeightedPopulationRowWeight vertices.elements.length classes coefficient row : Int) := by
  have counted := numeric_composition_population_weight vertices.elements.length classes
    (numericPopulationParts vertices.elements.length classes row)
  rw [numeric_population_parts_inverse] at counted
  rw [color_population_vector_coefficient_numeric, counted, ← Int.natCast_mul]
  rfl

/-- Exact composition-only grouping of all labeled cell assignments.
The observation may depend jointly on the entire population vector. -/
theorem numeric_weighted_population_assignments_grouping [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I) (coefficient : I → Nat)
    (value : NumericPopulationVector vertices.elements.length I → Int) :
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
      (vertices.elements.map (fun v => (coefficient (tags v) : Int))).prod *
        value (colorPopulationVector vertices tags))).sum =
      ((numericPopulationRowListing vertices.elements.length classes).elements.map (fun row =>
        (numericWeightedPopulationRowWeight vertices.elements.length classes coefficient row : Int) *
          value row.val)).sum := by
  classical
  have grouped := color_population_weighted_cells_grouping vertices classes coefficient value
  have restricted := numeric_population_row_supported_sum vertices.elements.length classes
    (colorPopulationVectorListing vertices classes)
    (fun counts => (colorPopulationVectorCoefficient vertices classes counts : Int) *
      (colorPopulationCellProduct classes vertices coefficient counts : Int) * value counts) (by
      intro counts wrong
      rw [color_population_vector_coefficient_numeric,
        numeric_color_population_wrong_total _ _ _ wrong, Int.natCast_zero,
        Int.zero_mul, Int.zero_mul])
  refine grouped.trans (restricted.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro row _
  rw [numeric_weighted_population_row_coefficient]

end ReducibleFlow.Formal


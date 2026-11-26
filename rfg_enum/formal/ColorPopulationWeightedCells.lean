module
public import FiberFunctionCoordinates

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

noncomputable def colorPopulationCellProduct (classes : FiniteListing I)
    (vertices : FiniteListing V) (coefficient : I → Nat)
    (counts : ColorPopulationVector vertices I) : Nat :=
  (classes.elements.map (fun cell => coefficient cell ^ (counts cell).val)).prod

theorem color_population_cell_product (vertices : FiniteListing V) (classes : FiniteListing I)
    (coefficient : I → Nat) (tags : V → I) :
    (vertices.elements.map (fun v => (coefficient (tags v) : Int))).prod =
      (colorPopulationCellProduct classes vertices coefficient (colorPopulationVector vertices tags) : Int) := by
  rw [product_map_nat_cast]
  exact congrArg (fun n : Nat => (n : Int))
    (color_population_product_by_vector vertices classes tags coefficient)

/-- Weighted multiplicity of a simultaneous cell population: the
multinomial assignment count times the product of cell counts to their
population powers. Impossible matrices retain coefficient zero. -/
theorem color_population_weighted_cell_multiplicity (vertices : FiniteListing V)
    (classes : FiniteListing I) (coefficient : I → Nat) (counts : ColorPopulationVector vertices I) :
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
      if colorPopulationVector vertices tags = counts then
        (vertices.elements.map (fun v => (coefficient (tags v) : Int))).prod else 0)).sum =
      (colorPopulationVectorCoefficient vertices classes counts : Int) *
        (colorPopulationCellProduct classes vertices coefficient counts : Int) := by
  have terms : (fun tags : V → I =>
      if colorPopulationVector vertices tags = counts then
        (vertices.elements.map (fun v => (coefficient (tags v) : Int))).prod else 0) =
      (fun tags => (colorPopulationCellProduct classes vertices coefficient counts : Int) *
        (if colorPopulationVector vertices tags = counts then (1 : Int) else 0)) := by
    funext tags
    by_cases same : colorPopulationVector vertices tags = counts
    · rw [if_pos same, if_pos same, Int.mul_one,
        color_population_cell_product vertices classes coefficient tags, same]
    · rw [if_neg same, if_neg same, Int.mul_zero]
  rw [terms, sum_map_mul_left_integer, color_population_vector_multiplicity, Int.mul_comm]

theorem color_population_weighted_cells_grouping (vertices : FiniteListing V)
    (classes : FiniteListing I) (coefficient : I → Nat)
    (value : ColorPopulationVector vertices I → Int) :
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tags =>
      (vertices.elements.map (fun v => (coefficient (tags v) : Int))).prod *
        value (colorPopulationVector vertices tags))).sum =
      ((colorPopulationVectorListing vertices classes).elements.map (fun counts =>
        (colorPopulationVectorCoefficient vertices classes counts : Int) *
          (colorPopulationCellProduct classes vertices coefficient counts : Int) * value counts)).sum := by
  have grouped := weighted_tag_grouping_integer (generalPiListing vertices (fun _ => classes)).elements
    (colorPopulationVectorListing vertices classes) (colorPopulationVector vertices)
    (fun tags => (vertices.elements.map (fun v => (coefficient (tags v) : Int))).prod) value
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [color_population_weighted_cell_multiplicity]

end ReducibleFlow.Formal


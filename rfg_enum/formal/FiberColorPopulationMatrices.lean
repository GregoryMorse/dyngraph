module
public import ColorPopulationWeightedCells

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {C : Type w}

open Classical

abbrev FiberColorPopulationMatrix (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) :=
  ∀ c, ColorPopulationVector (tagFiberListing vertices tag c) (cells c)

noncomputable def fiberColorPopulationMatrix (vertices : FiniteListing V) (tag : V → C)
    (cells : C → Type z) (values : ∀ v, cells (tag v)) : FiberColorPopulationMatrix vertices tag cells :=
  fun c => colorPopulationVector (tagFiberListing vertices tag c) (splitFiberFunction tag cells values c)

noncomputable def fiberColorPopulationMatrixListing (vertices : FiniteListing V)
    (classes : FiniteListing C) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c)) : FiniteListing (FiberColorPopulationMatrix vertices tag cells) :=
  generalPiListing classes (fun c => colorPopulationVectorListing (tagFiberListing vertices tag c) (cellClasses c))

noncomputable def fiberColorPopulationMatrixCoefficient (vertices : FiniteListing V)
    (classes : FiniteListing C) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c)) (coefficient : ∀ c, cells c → Nat)
    (matrix : FiberColorPopulationMatrix vertices tag cells) : Nat :=
  (classes.elements.map (fun c =>
    colorPopulationVectorCoefficient (tagFiberListing vertices tag c) (cellClasses c) (matrix c) *
      colorPopulationCellProduct (cellClasses c) (tagFiberListing vertices tag c) (coefficient c) (matrix c))).prod

/-- Exact joint old-class/new-cell population aggregation. Each row
has its own technology alphabet and exact cell counts. The value may
inspect the entire matrix; no separability of future weights is assumed. -/
theorem fiber_color_population_matrix_weighted_sum (vertices : FiniteListing V)
    (classes : FiniteListing C) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c)) (coefficient : ∀ c, cells c → Nat)
    (value : FiberColorPopulationMatrix vertices tag cells → Int) :
    ((generalPiListing vertices (fun v => cellClasses (tag v))).elements.map (fun values =>
      (vertices.elements.map (fun v => (coefficient (tag v) (values v) : Int))).prod *
        value (fiberColorPopulationMatrix vertices tag cells values))).sum =
      ((fiberColorPopulationMatrixListing vertices classes tag cells cellClasses).elements.map (fun matrix =>
        (fiberColorPopulationMatrixCoefficient vertices classes tag cells cellClasses coefficient matrix : Int) *
          value matrix)).sum := by
  let fibers := fun c => tagFiberListing vertices tag c
  let rowChoices := fun c => generalPiListing (fibers c) (fun _ => cellClasses c)
  let choices := generalPiListing classes rowChoices
  let populations := fun c => colorPopulationVectorListing (fibers c) (cellClasses c)
  let rowTag := fun c (parts : TagFiber tag c → cells c) => colorPopulationVector (fibers c) parts
  let rowWeight := fun c (parts : TagFiber tag c → cells c) =>
    ((fibers c).elements.map (fun vertex => (coefficient c (parts vertex) : Int))).prod
  let first : (∀ v, cells (tag v)) → Int := fun values =>
    (vertices.elements.map (fun v => (coefficient (tag v) (values v) : Int))).prod *
      value (fiberColorPopulationMatrix vertices tag cells values)
  let second : (∀ c, TagFiber tag c → cells c) → Int := fun parts =>
    (classes.elements.map (fun c => rowWeight c (parts c))).prod *
      value (fun c => rowTag c (parts c))
  have transported := weighted_sum_relabel_integer
    (generalPiListing vertices (fun v => cellClasses (tag v))) choices
    (fiberFunctionLabels tag cells) first second (fun values =>
      congrArg (fun weight => weight * value (fiberColorPopulationMatrix vertices tag cells values))
        (fiber_function_cell_product_integer vertices classes tag cells coefficient values))
  have grouped := weighted_pi_tag_grouping_integer classes rowChoices populations rowTag rowWeight value
  refine transported.trans (grouped.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro matrix _
  apply congrArg (fun weight => weight * value matrix)
  have rows : (classes.elements.map (fun c =>
      ((rowChoices c).elements.map (fun parts =>
        if rowTag c parts = matrix c then rowWeight c parts else 0)).sum)).prod =
      (classes.elements.map (fun c =>
        (colorPopulationVectorCoefficient (fibers c) (cellClasses c) (matrix c) : Int) *
          (colorPopulationCellProduct (cellClasses c) (fibers c) (coefficient c) (matrix c) : Int))).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro c _
    exact color_population_weighted_cell_multiplicity (fibers c) (cellClasses c) (coefficient c) (matrix c)
  refine rows.trans ?_
  change (classes.elements.map (fun c =>
    (colorPopulationVectorCoefficient (fibers c) (cellClasses c) (matrix c) : Int) *
      (colorPopulationCellProduct (cellClasses c) (fibers c) (coefficient c) (matrix c) : Int))).prod =
    ((classes.elements.map (fun c =>
      colorPopulationVectorCoefficient (fibers c) (cellClasses c) (matrix c) *
        colorPopulationCellProduct (cellClasses c) (fibers c) (coefficient c) (matrix c))).prod : Int)
  have castTerms : (fun c =>
      (colorPopulationVectorCoefficient (fibers c) (cellClasses c) (matrix c) : Int) *
        (colorPopulationCellProduct (cellClasses c) (fibers c) (coefficient c) (matrix c) : Int)) =
      (fun c => ((colorPopulationVectorCoefficient (fibers c) (cellClasses c) (matrix c) *
        colorPopulationCellProduct (cellClasses c) (fibers c) (coefficient c) (matrix c) : Nat) : Int)) := by
    funext c
    exact (Int.natCast_mul _ _).symm
  rw [castTerms, product_map_nat_cast]

end ReducibleFlow.Formal


module
public import ColorPopulationRealizer

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {C : Type w}

/-- Arithmetic guard and explicit listing-index allocation, with a harmless
default for impossible population vectors. -/
def colorPopulationOrderedOrDefault [DecidableEq V] (vertices : FiniteListing V)
    (classes : FiniteListing C) (counts : ColorPopulationVector vertices C) (fallback : C) : V → C :=
  if total : (classes.elements.map (fun c => (counts c).val)).sum = vertices.elements.length then
    colorPopulationOrderedAssignment vertices classes (fun c => (counts c).val) total
  else fun _ => fallback

theorem color_population_ordered_or_default_realizes [DecidableEq V] [DecidableEq C]
    (vertices : FiniteListing V) (classes : FiniteListing C)
    (counts : ColorPopulationVector vertices C) (fallback : C)
    (total : (classes.elements.map (fun c => (counts c).val)).sum = vertices.elements.length) :
    colorPopulationVector vertices (colorPopulationOrderedOrDefault vertices classes counts fallback) = counts := by
  unfold colorPopulationOrderedOrDefault
  rw [dif_pos total]
  exact color_population_ordered_assignment_realizes vertices classes counts total

theorem color_population_ordered_or_default_at_realized [DecidableEq V] [DecidableEq C]
    (vertices : FiniteListing V) (classes : FiniteListing C) (tag : V → C) (fallback : C) :
    colorPopulationVector vertices (colorPopulationOrderedOrDefault vertices classes
      (colorPopulationVector vertices tag) fallback) = colorPopulationVector vertices tag :=
  color_population_ordered_or_default_realizes vertices classes _ fallback
    (color_population_vector_total vertices classes tag)

/-- Rows are allocated explicitly in the actual old-class fibers. This
mathematical wrapper uses existing finite fiber listings; its allocation
primitive above is computable and does not choose a representative. -/
def tagFiberOrderedDecidableEq [DecidableEq V] (tag : V → C) (c : C) :
    DecidableEq (TagFiber tag c) :=
  inferInstanceAs (DecidableEq {v : V // tag v = c})

noncomputable def fiberColorPopulationCanonicalValues [DecidableEq V]
    (vertices : FiniteListing V) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c)) (fallback : ∀ c, cells c)
    (matrix : FiberColorPopulationMatrix vertices tag cells) : ∀ v, cells (tag v) := by
  letI : ∀ c, DecidableEq (TagFiber tag c) := tagFiberOrderedDecidableEq tag
  exact joinFiberFunction tag cells (fun c => colorPopulationOrderedOrDefault
    (tagFiberListing vertices tag c) (cellClasses c) (matrix c) (fallback c))

theorem fiber_color_population_canonical_matrix [DecidableEq V]
    (vertices : FiniteListing V) (tag : V → C) (cells : C → Type z)
    [∀ c, DecidableEq (cells c)]
    (cellClasses : ∀ c, FiniteListing (cells c)) (fallback : ∀ c, cells c)
    (matrix : FiberColorPopulationMatrix vertices tag cells)
    (totals : ∀ c, ((cellClasses c).elements.map (fun cell => (matrix c cell).val)).sum =
      (tagFiberListing vertices tag c).elements.length) :
    fiberColorPopulationMatrix vertices tag cells
      (fiberColorPopulationCanonicalValues vertices tag cells cellClasses fallback matrix) = matrix := by
  letI : ∀ c, DecidableEq (TagFiber tag c) := tagFiberOrderedDecidableEq tag
  funext c
  unfold fiberColorPopulationMatrix fiberColorPopulationCanonicalValues
  rw [split_join_fiber_function]
  exact color_population_ordered_or_default_realizes
    (tagFiberListing vertices tag c) (cellClasses c) (matrix c) (fallback c) (totals c)

theorem fiber_color_population_canonical_at_realized [DecidableEq V]
    (vertices : FiniteListing V) (tag : V → C) (cells : C → Type z)
    [∀ c, DecidableEq (cells c)]
    (cellClasses : ∀ c, FiniteListing (cells c)) (fallback : ∀ c, cells c)
    (values : ∀ v, cells (tag v)) :
    fiberColorPopulationMatrix vertices tag cells
      (fiberColorPopulationCanonicalValues vertices tag cells cellClasses fallback
        (fiberColorPopulationMatrix vertices tag cells values)) =
      fiberColorPopulationMatrix vertices tag cells values := by
  apply fiber_color_population_canonical_matrix vertices tag cells cellClasses fallback
  intro c
  exact color_population_vector_total (tagFiberListing vertices tag c) (cellClasses c)
    (splitFiberFunction tag cells values c)

end ReducibleFlow.Formal


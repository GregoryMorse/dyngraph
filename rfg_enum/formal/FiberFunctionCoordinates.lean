module
public import ColorPopulationVectors
public import SubsetFiberMultiplicities
public import WeightedTagBits

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {C : Type w}

def splitFiberFunction (tag : V → C) (cells : C → Type z)
    (values : ∀ v, cells (tag v)) : ∀ c, TagFiber tag c → cells c :=
  fun _ vertex => vertex.property ▸ values vertex.val

def joinFiberFunction (tag : V → C) (cells : C → Type z)
    (parts : ∀ c, TagFiber tag c → cells c) : ∀ v, cells (tag v) :=
  fun v => parts (tag v) ⟨v, rfl⟩

theorem join_split_fiber_function (tag : V → C) (cells : C → Type z)
    (values : ∀ v, cells (tag v)) :
    joinFiberFunction tag cells (splitFiberFunction tag cells values) = values := rfl

theorem split_join_fiber_function (tag : V → C) (cells : C → Type z)
    (parts : ∀ c, TagFiber tag c → cells c) :
    splitFiberFunction tag cells (joinFiberFunction tag cells parts) = parts := by
  funext c vertex
  rcases vertex with ⟨v, same⟩
  cases same
  rfl

def fiberFunctionLabels (tag : V → C) (cells : C → Type z) :
    LabelIso (∀ v, cells (tag v)) (∀ c, TagFiber tag c → cells c) :=
  ⟨splitFiberFunction tag cells, joinFiberFunction tag cells,
    join_split_fiber_function tag cells, split_join_fiber_function tag cells⟩

/-- Group a product of class-dependent cell coefficients along the
literal disjoint old-class fibers. Empty classes contribute one. -/
theorem fiber_function_cell_product (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (cells : C → Type z) (coefficient : ∀ c, cells c → Nat)
    (values : ∀ v, cells (tag v)) :
    (vertices.elements.map (fun v => coefficient (tag v) (values v))).prod =
      (classes.elements.map (fun c =>
        ((tagFiberListing vertices tag c).elements.map (fun vertex =>
          coefficient c (splitFiberFunction tag cells values c vertex))).prod)).prod := by
  have grouped := product_group_by_fibers vertices classes tag
    (fun v => coefficient (tag v) (values v))
  refine grouped.trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro c _
  apply congrArg List.prod
  apply List.map_congr_left
  intro vertex _
  rcases vertex with ⟨v, same⟩
  cases same
  rfl

theorem fiber_function_cell_product_integer (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (cells : C → Type z) (coefficient : ∀ c, cells c → Nat)
    (values : ∀ v, cells (tag v)) :
    (vertices.elements.map (fun v => (coefficient (tag v) (values v) : Int))).prod =
      (classes.elements.map (fun c =>
        ((tagFiberListing vertices tag c).elements.map (fun vertex =>
          (coefficient c (splitFiberFunction tag cells values c vertex) : Int))).prod)).prod := by
  rw [product_map_nat_cast]
  rw [fiber_function_cell_product vertices classes tag cells coefficient values]
  rw [color_population_product_integer_cast]
  apply congrArg List.prod
  apply List.map_congr_left
  intro c _
  exact color_population_product_integer_cast _ _

end ReducibleFlow.Formal


module
public import FiberColorPopulationRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z q
variable {V : Type u} {C : Type w} {J : Type q}

open Classical

theorem color_population_weighted_sum (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (weight : C → Nat) :
    (vertices.elements.map (fun v => weight (tag v))).sum =
      (classes.elements.map (fun c => (colorPopulationVector vertices tag c).val * weight c)).sum := by
  have grouped := finite_weighted_grouping vertices.elements classes tag weight
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  have size := selection_size_listing vertices (fun v => tag v = c)
  change (tagFiberListing vertices tag c).elements.length =
    (vertices.elements.filter (fun v => decide (tag v = c))).length at size
  exact congrArg (fun n => n * weight c) size.symm

theorem fiber_function_weight_sum (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (cells : C → Type z) (values : ∀ v, cells (tag v))
    (weight : ∀ c, cells c → Nat) :
    (vertices.elements.map (fun v => weight (tag v) (values v))).sum =
      (classes.elements.map (fun c => ((tagFiberListing vertices tag c).elements.map
        (fun vertex => weight c (splitFiberFunction tag cells values c vertex))).sum)).sum := by
  let parts := sigmaListing classes (tagFiberListing vertices tag)
  let partWeight : Sigma (TagFiber tag) → Nat :=
    fun part => weight part.fst (splitFiberFunction tag cells values part.fst part.snd)
  have transported := weighted_sum_relabel vertices parts (tagFiberCoordinates tag)
    (fun v => weight (tag v) (values v)) partWeight (fun _ => rfl)
  exact transported.trans (weighted_sigma_sum classes (tagFiberListing vertices tag) partWeight)

/-- Deterministic pushforward of a joint population matrix. It is a
finite sum of row counts, not a choice of source representatives. -/
noncomputable def fiberPopulationObservationCount (vertices : FiniteListing V)
    (classes : FiniteListing C) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c))
    (matrix : FiberColorPopulationMatrix vertices tag cells)
    (observation : ∀ c, cells c → J) (j : J) : Nat :=
  (classes.elements.map (fun c => ((cellClasses c).elements.map (fun cell =>
    if observation c cell = j then (matrix c cell).val else 0)).sum)).sum

theorem fiber_population_observation_count (vertices : FiniteListing V)
    (classes : FiniteListing C) (tag : V → C) (cells : C → Type z)
    (cellClasses : ∀ c, FiniteListing (cells c)) (values : ∀ v, cells (tag v))
    (observation : ∀ c, cells c → J) (j : J) :
    (tagFiberListing vertices (fun v => observation (tag v) (values v)) j).elements.length =
      fiberPopulationObservationCount vertices classes tag cells cellClasses
        (fiberColorPopulationMatrix vertices tag cells values) observation j := by
  have first := sum_map_indicator_filter vertices.elements
    (fun v => observation (tag v) (values v)) j 1
  rw [Nat.mul_one] at first
  have size := selection_size_listing vertices
    (fun v => observation (tag v) (values v) = j)
  change (tagFiberListing vertices (fun v => observation (tag v) (values v)) j).elements.length =
    (vertices.elements.filter (fun v => decide (observation (tag v) (values v) = j))).length at size
  refine size.trans (first.symm.trans ?_)
  rw [fiber_function_weight_sum vertices classes tag cells values
    (fun c cell => if observation c cell = j then 1 else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw [color_population_weighted_sum (tagFiberListing vertices tag c) (cellClasses c)
    (splitFiberFunction tag cells values c) (fun cell => if observation c cell = j then 1 else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cell _
  by_cases same : observation c cell = j
  · simp only [if_pos same, Nat.mul_one]
    rfl
  · simp only [if_neg same, Nat.mul_zero]

end ReducibleFlow.Formal


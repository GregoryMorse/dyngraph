module
public import ExponentialSeriesCoefficients
public import IntegerSums

@[expose] public section

namespace ReducibleFlow.Formal

theorem integer_bell_nat_content (content : Nat → Nat) (n k : Nat) :
    integerBellTable (fun m => (content m : Int)) n k = (BlockTable content n k : Int) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero => cases k <;> rw [integerBellTable, BlockTable] <;> rfl
    | succ n =>
      cases k with
      | zero => rw [integerBellTable, BlockTable]; rfl
      | succ k =>
        rw [integerBellTable, BlockTable, ← sum_map_nat_cast]
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [ih (n - i.val) (by omega) k, Int.natCast_mul, Int.natCast_mul]

theorem integer_bell_cone_blocks (n k : Nat) :
    integerBellTable (fun m => ((m * ConeNumber m : Nat) : Int)) n k = (ConeBlockNumber n k : Int) :=
  (integer_bell_nat_content (fun m => m * ConeNumber m) n k).trans
    (congrArg Int.ofNat (block_table_agrees_cones n k))

def exponentialSeriesCompose (outer inner : IntegerSeries) : IntegerSeries :=
  fun n => ((List.finRange (n + 1)).map (fun k => integerBellTable inner n k.val * outer k.val)).sum

noncomputable def flatGraphSeries : IntegerSeries := fun n => (FlatNumber n : Int)
noncomputable def focusForestSeries : IntegerSeries := fun n => (FocusTopNumber n : Int)
noncomputable def pointedConeSeries : IntegerSeries := fun n => ((n * ConeNumber n : Nat) : Int)

/-- The actual graph-family convolution is exactly EGF Bell composition,
including the constant coefficient and the empty block layer. -/
theorem flat_graph_series_composition (n : Nat) :
    flatGraphSeries n = exponentialSeriesCompose focusForestSeries pointedConeSeries n := by
  unfold flatGraphSeries exponentialSeriesCompose focusForestSeries pointedConeSeries
  rw [flat_number_convolution, ← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  rw [integer_bell_cone_blocks, Int.natCast_mul]

/-- Multiplication by x in factorial-scaled EGF coordinates gives
G = x (2F - 1), now with F and G from actual counted graph families. -/
theorem pointed_cone_series_shift (n : Nat) :
    pointedConeSeries (n + 1) = (n + 1 : Nat) * (2 * flatGraphSeries n - exponentialSeriesOne n) := by
  cases n with
  | zero => simp [pointedConeSeries, flatGraphSeries, exponentialSeriesOne, cone_number_singleton, flat_number_zero]
  | succ n =>
    unfold pointedConeSeries flatGraphSeries exponentialSeriesOne
    rw [cone_number_double_flat]
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl,
      Nat.succ_ne_zero, if_false, Int.sub_zero, Int.mul_assoc]

end ReducibleFlow.Formal


module
public import OeisFlatReturnFiniteEvaluation

@[expose] public section

/-! The count_flat_all_valid export's actual cone/Bell/forest recurrence.
The only recursive flat queries use strictly earlier coefficients. The
anchored block sum and its omitted zero tail are proved for every size. -/
namespace ReducibleFlow.Formal

def oeisFlatForestChild (series : IntegerSeries) : IntegerSeries :=
  fun n => 2 * exponentialSeriesExp series n - exponentialSeriesOne n - series n

theorem oeis_flat_forest_child_causal : SeriesCausal oeisFlatForestChild :=
  subtract_series_operator_causal _ _
    (subtract_series_operator_causal _ _
      (scale_series_operator_causal 2 exponentialSeriesExp exponential_series_exp_causal)
      (constant_series_operator_causal exponentialSeriesOne)) identity_series_operator_causal

def oeisFlatForestTree : IntegerSeries := solveShiftedSeries oeisFlatForestChild (fun n => (n : Int))

def oeisFlatAssemblyNative : IntegerSeries := exponentialSeriesExp oeisFlatForestTree

theorem oeis_flat_forest_tree_model : oeisFlatForestTree = focusTreeSeries :=
  (shifted_series_unique oeisFlatForestChild (fun n => (n : Int)) oeis_flat_forest_child_causal
    focusTreeSeries focus_tree_series_zero focus_tree_series_equation).symm

theorem oeis_flat_assembly_native_model : oeisFlatAssemblyNative = focusForestSeries := by
  unfold oeisFlatAssemblyNative
  rw [oeis_flat_forest_tree_model]
  exact focus_forest_series_as_exp.symm

def oeisFlatPointedContent (flat : IntegerSeries) : IntegerSeries
  | 0 => 0
  | 1 => 1
  | k + 2 => (k + 2 : Nat) * (2 * flat (k + 1))

def oeisFlatProductionRule : ∀ n : Nat, (Fin n → Int) → Int
  | 0 => fun _ => 1
  | n + 1 => fun prior => exponentialSeriesCompose oeisFlatAssemblyNative
      (oeisFlatPointedContent (completeSeriesPrefix prior)) (n + 1)

def oeisFlatProductionCount : IntegerSeries := solveSeriesRule oeisFlatProductionRule

theorem oeis_flat_pointed_source_prefix (n k : Nat) (bounded : k ≤ n + 1) :
    pointedConeSeries k =
      oeisFlatPointedContent (completeSeriesPrefix (fun i : Fin (n + 1) => flatGraphSeries i.val)) k := by
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      change ((1 * ConeNumber 1 : Nat) : Int) = 1
      rw [cone_number_singleton]
      rfl
    | succ k =>
      change pointedConeSeries (k + 2) = (k + 2 : Nat) *
        (2 * completeSeriesPrefix (fun i : Fin (n + 1) => flatGraphSeries i.val) (k + 1))
      unfold completeSeriesPrefix
      rw [dite_eq_left (show k + 1 < n + 1 by omega)]
      unfold pointedConeSeries flatGraphSeries
      rw [cone_number_double_flat]
      simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl]

theorem oeis_flat_source_production_rule (n : Nat) :
    flatGraphSeries n = oeisFlatProductionRule n (fun i => flatGraphSeries i.val) := by
  cases n with
  | zero =>
    change (FlatNumber 0 : Int) = 1
    rw [flat_number_zero]
    rfl
  | succ n =>
    rw [flat_graph_series_composition]
    change exponentialSeriesCompose focusForestSeries pointedConeSeries (n + 1) =
      exponentialSeriesCompose oeisFlatAssemblyNative _ (n + 1)
    rw [oeis_flat_assembly_native_model]
    unfold exponentialSeriesCompose
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    rw [integer_bell_table_prefix (n + 1) k.val _ _ (oeis_flat_pointed_source_prefix n)]

theorem oeis_flat_production_model : oeisFlatProductionCount = flatGraphSeries :=
  (series_rule_unique oeisFlatProductionRule flatGraphSeries oeis_flat_source_production_rule).symm

theorem oeis_flat_production_block_truncated (content : IntegerSeries) (n k : Nat) (bounded : k ≤ n) :
    integerBellTable content (n + 1) (k + 1) =
      ((List.finRange (n - k + 1)).map (fun i =>
        (Binomial n i.val : Int) * content (i.val + 1) * integerBellTable content (n - i.val) k)).sum := by
  rw [integerBellTable]
  let weight : Nat → Int := fun i =>
    (Binomial n i : Int) * content (i + 1) * integerBellTable content (n - i) k
  change IntPrefixSum (n + 1) weight = IntPrefixSum (n - k + 1) weight
  apply int_prefix_sum_truncate weight (n - k + 1) (n + 1)
  · omega
  · intro i lower upper
    unfold weight
    rw [integer_bell_above_size content (n - i) k (by omega), Int.mul_zero]

theorem oeis_flat_production_positive_sum (n : Nat) (prior : Fin (n + 1) → Int) :
    oeisFlatProductionRule (n + 1) prior =
      ((List.finRange (n + 1)).map (fun j =>
        integerBellTable (oeisFlatPointedContent (completeSeriesPrefix prior)) (n + 1) (j.val + 1) *
          oeisFlatAssemblyNative (j.val + 1))).sum := by
  change exponentialSeriesCompose _ _ (n + 1) = _
  unfold exponentialSeriesCompose
  rw [List.finRange_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Fin.val_zero, Fin.val_succ]
  rw [show integerBellTable _ (n + 1) 0 = 0 from by rw [integerBellTable], Int.zero_mul, Int.zero_add]

/-- This exported recurrence uses the same n, singleton cone, doubled
larger cones, anchored Bell factors and forest sum as the public query. -/
def A400560ProductionNative (n : Nat) : Nat := (oeisFlatProductionCount n).toNat

theorem a400560_production_native_export (n : Nat) :
    A400560ProductionNative n = A400560EntryNumber n := by
  unfold A400560ProductionNative
  rw [oeis_flat_production_model]
  change (FlatNumber n : Int).toNat = A400560EntryNumber n
  rw [Int.toNat_natCast, a400560_literal_count]

theorem a400560_production_coefficient_route_equal (n : Nat) :
    A400560ProductionNative n = A400560Native n :=
  (a400560_production_native_export n).trans (a400560_native_export n).symm

end ReducibleFlow.Formal


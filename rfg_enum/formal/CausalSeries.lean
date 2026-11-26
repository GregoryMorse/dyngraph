module
public import FinitePrefixSum

@[expose] public section

namespace ReducibleFlow.Formal

abbrev IntegerSeries := Nat → Int

def SeriesAgreeThrough (n : Nat) (first second : IntegerSeries) : Prop :=
  ∀ j, j ≤ n → first j = second j

def SeriesCausal (operator : IntegerSeries → IntegerSeries) : Prop :=
  ∀ n first second, SeriesAgreeThrough n first second → operator first n = operator second n

def completeSeriesPrefix {n : Nat} (prior : Fin n → Int) : IntegerSeries :=
  fun j => if bound : j < n then prior ⟨j, bound⟩ else 0

def solveSeriesRule (rule : ∀ n : Nat, (Fin n → Int) → Int) (n : Nat) : Int :=
  rule n (fun i => solveSeriesRule rule i.val)
termination_by n
decreasing_by exact i.isLt

theorem solve_series_rule_equation (rule : ∀ n : Nat, (Fin n → Int) → Int) (n : Nat) :
    solveSeriesRule rule n = rule n (fun i => solveSeriesRule rule i.val) := by
  rw [solveSeriesRule]

theorem series_rule_unique (rule : ∀ n : Nat, (Fin n → Int) → Int) (series : IntegerSeries)
    (equation : ∀ n, series n = rule n (fun i => series i.val)) : series = solveSeriesRule rule := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [equation n, solve_series_rule_equation]
    apply congrArg (rule n)
    funext i
    exact ih i.val i.isLt

def shiftedSeriesRule (operator : IntegerSeries → IntegerSeries) (scale : Nat → Int) :
    ∀ n : Nat, (Fin n → Int) → Int
  | 0 => fun _ => 0
  | n + 1 => fun prior => scale (n + 1) * operator (completeSeriesPrefix prior) n

def solveShiftedSeries (operator : IntegerSeries → IntegerSeries) (scale : Nat → Int) : IntegerSeries :=
  solveSeriesRule (shiftedSeriesRule operator scale)

theorem shifted_series_zero (operator : IntegerSeries → IntegerSeries) (scale : Nat → Int) :
    solveShiftedSeries operator scale 0 = 0 := by
  unfold solveShiftedSeries
  rw [solve_series_rule_equation]
  rfl

theorem shifted_series_equation (operator : IntegerSeries → IntegerSeries) (scale : Nat → Int)
    (causal : SeriesCausal operator) (n : Nat) :
    solveShiftedSeries operator scale (n + 1) =
      scale (n + 1) * operator (solveShiftedSeries operator scale) n := by
  unfold solveShiftedSeries
  rw [solve_series_rule_equation]
  change scale (n + 1) * operator
    (completeSeriesPrefix (fun i : Fin (n + 1) => solveSeriesRule (shiftedSeriesRule operator scale) i.val)) n = _
  apply congrArg (fun v => scale (n + 1) * v)
  apply causal n
  intro j bounded
  unfold completeSeriesPrefix
  rw [dif_pos (by omega)]

theorem shifted_series_unique (operator : IntegerSeries → IntegerSeries) (scale : Nat → Int)
    (causal : SeriesCausal operator) (series : IntegerSeries) (zero : series 0 = 0)
    (equation : ∀ n, series (n + 1) = scale (n + 1) * operator series n) :
    series = solveShiftedSeries operator scale := by
  apply series_rule_unique
  intro n
  cases n with
  | zero => exact zero
  | succ n =>
    rw [equation n]
    change scale (n + 1) * operator series n = scale (n + 1) *
      operator (completeSeriesPrefix (fun i : Fin (n + 1) => series i.val)) n
    apply congrArg (fun v => scale (n + 1) * v)
    apply causal n
    intro j bounded
    unfold completeSeriesPrefix
    rw [dif_pos (by omega)]

theorem constant_series_operator_causal (constant : IntegerSeries) : SeriesCausal (fun _ => constant) :=
  fun _ _ _ _ => rfl

theorem identity_series_operator_causal : SeriesCausal (fun series => series) :=
  fun n _ _ same => same n (Nat.le_refl _)

theorem add_series_operator_causal (first second : IntegerSeries → IntegerSeries)
    (firstCausal : SeriesCausal first) (secondCausal : SeriesCausal second) :
    SeriesCausal (fun series n => first series n + second series n) := by
  intro n a b same
  change first a n + second a n = first b n + second b n
  rw [firstCausal n a b same, secondCausal n a b same]

theorem subtract_series_operator_causal (first second : IntegerSeries → IntegerSeries)
    (firstCausal : SeriesCausal first) (secondCausal : SeriesCausal second) :
    SeriesCausal (fun series n => first series n - second series n) := by
  intro n a b same
  change first a n - second a n = first b n - second b n
  rw [firstCausal n a b same, secondCausal n a b same]

theorem scale_series_operator_causal (factor : Int) (operator : IntegerSeries → IntegerSeries)
    (causal : SeriesCausal operator) : SeriesCausal (fun series n => factor * operator series n) := by
  intro n a b same
  change factor * operator a n = factor * operator b n
  rw [causal n a b same]

def exponentialSeriesProduct (first second : IntegerSeries) : IntegerSeries :=
  fun n => ((List.finRange (n + 1)).map (fun i =>
    (Binomial n i.val : Int) * first i.val * second (n - i.val))).sum

theorem product_series_operator_causal (first second : IntegerSeries → IntegerSeries)
    (firstCausal : SeriesCausal first) (secondCausal : SeriesCausal second) :
    SeriesCausal (fun series => exponentialSeriesProduct (first series) (second series)) := by
  intro n a b same
  unfold exponentialSeriesProduct
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  have smaller : i.val ≤ n := by omega
  have left := firstCausal i.val a b (fun j bound => same j (Nat.le_trans bound smaller))
  have right := secondCausal (n - i.val) a b (fun j bound => same j (by omega))
  rw [left, right]

end ReducibleFlow.Formal


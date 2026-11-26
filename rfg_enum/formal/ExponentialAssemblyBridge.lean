module
public import SetPartitionCoefficients
public import IntegerSums

@[expose] public section

namespace ReducibleFlow.Formal

theorem integer_bell_above_size (content : IntegerSeries) (n k : Nat) (above : n < k) :
    integerBellTable content n k = 0 := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero => cases k with
      | zero => omega
      | succ k => rw [integerBellTable]
    | succ n => cases k with
      | zero => omega
      | succ k =>
        rw [integerBellTable]
        have terms : ∀ i : Fin (n + 1),
            (Binomial n i.val : Int) * content (i.val + 1) * integerBellTable content (n - i.val) k = 0 := by
          intro i
          rw [ih (n - i.val) (by omega) k (by omega), Int.mul_zero]
        exact (congrArg List.sum (List.map_congr_left (fun i _ => terms i))).trans
          (sum_map_zero_integer _)

theorem integer_bell_total_truncate (content : IntegerSeries) (m n : Nat) (bounded : m ≤ n) :
    ((List.finRange (n + 1)).map (fun k => integerBellTable content m k.val)).sum =
      exponentialSeriesExp content m := by
  change IntPrefixSum (n + 1) (integerBellTable content m) =
    IntPrefixSum (m + 1) (integerBellTable content m)
  exact int_prefix_sum_truncate _ _ _ (by omega)
    (fun k lower _ => integer_bell_above_size content m k (by omega))

/-- Factorial-scaled exp(T) has the anchored-block recurrence. Its zero-tail
truncation and exchanged finite sums are proved, not inferred numerically. -/
theorem exponential_series_exp_recurrence (content : IntegerSeries) (n : Nat) :
    exponentialSeriesExp content (n + 1) =
      ((List.finRange (n + 1)).map (fun i =>
        (Binomial n i.val : Int) * content (i.val + 1) * exponentialSeriesExp content (n - i.val))).sum := by
  have head := int_prefix_sum_head (n + 1) (integerBellTable content (n + 1))
  rw [integerBellTable, Int.zero_add] at head
  change exponentialSeriesExp content (n + 1) =
    ((List.finRange (n + 1)).map (fun k => integerBellTable content (n + 1) (k.val + 1))).sum at head
  refine head.trans ?_
  have rows : ∀ k : Fin (n + 1), integerBellTable content (n + 1) (k.val + 1) =
      ((List.finRange (n + 1)).map (fun i =>
        (Binomial n i.val : Int) * content (i.val + 1) * integerBellTable content (n - i.val) k.val)).sum := by
    intro k
    rw [integerBellTable]
  have changed := congrArg List.sum (List.map_congr_left
    (l := List.finRange (n + 1)) (fun k _ => rows k))
  have exchanged := sum_map_exchange_integer (List.finRange (n + 1)) (List.finRange (n + 1))
    (fun k i => (Binomial n i.val : Int) * content (i.val + 1) * integerBellTable content (n - i.val) k.val)
  refine changed.trans (exchanged.trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [sum_map_mul_left_integer, integer_bell_total_truncate content (n - i.val) n (by omega)]

theorem partition_exponential_as_series (content : Nat → Nat) (n : Nat) :
    (partitionExponential content n : Int) = exponentialSeriesExp (fun m => (content m : Int)) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [partitionExponential, exponential_series_exp_zero]; rfl
    | succ n =>
      rw [partitionExponential, ← sum_map_nat_cast, exponential_series_exp_recurrence]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [Int.natCast_mul, Int.natCast_mul, ih (n - i.val) (by omega)]

/-- The actual weighted forest species satisfies Forest = exp(Tree) at every
factorial-scaled coefficient. No tree-system solution is assumed here. -/
theorem focus_forest_series_exponential (n : Nat) :
    (FocusTopNumber n : Int) = exponentialSeriesExp (fun m => (FocusTreeNumber m : Int)) n :=
  (congrArg (fun count : Nat => (count : Int)) (focus_forest_exponential_recurrence n)).trans
    (partition_exponential_as_series FocusTreeNumber n)

end ReducibleFlow.Formal


module
public import RefinedDAGBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def refinedShootingKernel (p m r : Nat) : Int :=
  IntPrefixSum (m + 1) (fun v => AlternatingSign (m - v) * (Binomial m v : Int) *
    (((2 ^ (v + r) - 1) ^ p : Nat) : Int))

theorem refined_shooting_kernel_exact (p m r : Nat) :
    refinedShootingKernel p m r = (CoverageLiftNumber p r m : Int) :=
  (onto_mandatory_free_targets_formula p m r).symm

def dagSourceSinkTable : Nat → Nat → Nat → Int
  | 0, k, l => if k = 0 ∧ l = 0 then 1 else 0
  | n + 1, k, l => if k = 0 ∨ n + 1 < k ∨ n + 1 < l then 0 else
      (Binomial (n + 1) k : Int) * IntPrefixSum (k + 1) (fun i =>
        IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s =>
          dagSourceSinkTable (n + 1 - k) m s * ((Binomial k i : Int) *
            refinedShootingKernel (k - i) m (n + 1 - k - m) * (if i + s = l then (1 : Int) else 0)))))
termination_by n => n
decreasing_by all_goals omega

theorem dag_source_sink_table_exact (n k l : Nat) :
    dagSourceSinkTable n k l = (DAGSourceSinkNumber n k l : Int) := by
  induction n using Nat.strongRecOn generalizing k l with
  | ind n ih =>
    cases n with
    | zero =>
      rw [dagSourceSinkTable, dag_source_sink_number_zero]
      by_cases empty : k = 0 ∧ l = 0
      · rw [if_pos empty, if_pos empty]
        rfl
      · rw [if_neg empty, if_neg empty]
        rfl
    | succ n =>
      rw [dagSourceSinkTable]
      by_cases bad : k = 0 ∨ n + 1 < k ∨ n + 1 < l
      · rw [if_pos bad]
        rcases bad with zero | large
        · rw [zero, dag_source_sink_number_no_sources (n + 1) l (by omega)]
          rfl
        · rw [dag_source_sink_number_above_bound (n + 1) k l large]
          rfl
      · rw [if_neg bad, dag_source_sink_number_source_recurrence (n + 1) k l (by omega)]
        unfold dagSourceLayerNumericWeight
        apply congrArg (fun value : Int => (Binomial (n + 1) k : Int) * value)
        apply int_prefix_sum_congr
        intro i _
        apply int_prefix_sum_congr
        intro m _
        apply int_prefix_sum_congr
        intro s _
        rw [ih (n + 1 - k) (by omega) m s, refined_shooting_kernel_exact]

theorem dag_source_sink_table_nonnegative (n k l : Nat) : 0 ≤ dagSourceSinkTable n k l := by
  rw [dag_source_sink_table_exact]
  omega

theorem dag_source_sink_table_zero (k l : Nat) :
    dagSourceSinkTable 0 k l = if k = 0 ∧ l = 0 then 1 else 0 := by
  rw [dagSourceSinkTable]

theorem dag_source_sink_table_no_sources (n l : Nat) (positive : 0 < n) : dagSourceSinkTable n 0 l = 0 := by
  rw [dag_source_sink_table_exact, dag_source_sink_number_no_sources n l positive]
  rfl

theorem dag_source_sink_table_no_sinks (n k : Nat) (positive : 0 < n) : dagSourceSinkTable n k 0 = 0 := by
  rw [dag_source_sink_table_exact, dag_source_sink_number_no_sinks n k positive]
  rfl

theorem dag_source_sink_table_above_bound (n k l : Nat) (large : n < k ∨ n < l) : dagSourceSinkTable n k l = 0 := by
  rw [dag_source_sink_table_exact, dag_source_sink_number_above_bound n k l large]
  rfl

end ReducibleFlow.Formal


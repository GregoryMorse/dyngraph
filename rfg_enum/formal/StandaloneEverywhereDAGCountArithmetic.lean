module
public import StandaloneEverywhereDAGCache
public import StandaloneEverywhereBellMemo

@[expose] public section

/-! Whole source/sink count observations for the actual sparse DAG loop.
The omitted source/isolated-source pairs have zero mathematical weight. -/
namespace ReducibleFlow.Formal

def standaloneEverywhereDAGCountObservation (n : Nat) (observe : Nat × Nat → Int) : Int :=
  IntPrefixSum (n + 1) (fun k => IntPrefixSum (n + 1) (fun l =>
    dagSourceSinkTable n k l * observe (k, l)))

def standaloneEverywhereDAGCountTerm (n k i : Nat) (observe : Nat × Nat → Int) : Int :=
  standaloneEverywhereDAGCountObservation (n - k) (fun key =>
    (Binomial n k : Int) * (Binomial k i : Int) *
      standaloneEverywhereShoot (k - i) key.1 (n - k - key.1) * observe (k, key.2 + i))

theorem standalone_everywhere_dag_count_term_skipped (n k i : Nat)
    (bounded : k ≤ n) (indexBound : i ≤ k) (skipped : standaloneEverywhereDAGSkip n k i)
    (observe : Nat × Nat → Int) : standaloneEverywhereDAGCountTerm n k i observe = 0 := by
  unfold standaloneEverywhereDAGCountTerm standaloneEverywhereDAGCountObservation
  have terms : ∀ m l, dagSourceSinkTable (n - k) m l *
      ((Binomial n k : Int) * (Binomial k i : Int) *
        standaloneEverywhereShoot (k - i) m (n - k - m) * observe (k, l + i)) = 0 := by
    intro m l
    have zero := standalone_everywhere_dag_skipped_weight n k i m l bounded indexBound skipped
    calc
      _ = (dagSourceSinkTable (n - k) m l * standaloneEverywhereShoot (k - i) m (n - k - m)) *
          ((Binomial n k : Int) * (Binomial k i : Int) * observe (k, l + i)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 0 := by rw [zero, Int.zero_mul]
  simp only [terms, int_prefix_sum_constant_zero]

theorem standalone_everywhere_dag_count_layer (n k : Nat) (observe : Nat × Nat → Int) :
    IntPrefixSum (k + 1) (fun i => standaloneEverywhereDAGCountTerm n k i observe) =
      (Binomial n k : Int) * dagSourceLayerNumericWeight k (n - k) (fun l => observe (k, l)) := by
  unfold standaloneEverywhereDAGCountTerm standaloneEverywhereDAGCountObservation dagSourceLayerNumericWeight
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro i _
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro m _
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro l _
  dsimp only
  rw [dag_source_sink_table_exact, standalone_everywhere_shoot_count, Nat.add_comm l i]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem standalone_everywhere_dag_count_peeling (n : Nat) (observe : Nat × Nat → Int) :
    standaloneEverywhereDAGCountObservation n observe =
      IntPrefixSum (n + 1) (fun k => IntPrefixSum (k + 1)
        (fun i => standaloneEverywhereDAGCountTerm n k i observe)) := by
  have counted := dag_source_sink_weighted_sum (finListing n) (fun k l => observe (k, l))
  have peeled := dag_source_sink_weighted_peeling (finListing n) (fun k l => observe (k, l))
  rw [fin_listing_length] at counted peeled
  calc
    _ = IntPrefixSum (n + 1) (fun k => IntPrefixSum (n + 1)
        (fun l => (DAGSourceSinkNumber n k l : Int) * observe (k, l))) := by
          unfold standaloneEverywhereDAGCountObservation
          apply int_prefix_sum_congr
          intro k _
          apply int_prefix_sum_congr
          intro l _
          rw [dag_source_sink_table_exact]
    _ = _ := counted.symm.trans (peeled.trans (int_prefix_sum_congr (n + 1) _ _
      (fun k _ => (standalone_everywhere_dag_count_layer n k observe).symm)))

theorem standalone_everywhere_dag_count_positive_sizes (n : Nat) (positive : 0 < n)
    (observe : Nat × Nat → Int) :
    standaloneEverywhereDAGCountObservation n observe =
      ((List.range' 1 n).map (fun k => ((List.range (k + 1)).map
        (fun i => if standaloneEverywhereDAGSkip n k i then 0 else
          standaloneEverywhereDAGCountTerm n k i observe)).sum)).sum := by
  have zero : IntPrefixSum 1 (fun i => standaloneEverywhereDAGCountTerm n 0 i observe) = 0 := by
    rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero]
    exact standalone_everywhere_dag_count_term_skipped n 0 0 (by omega) (by omega)
      (Or.inl ⟨positive, rfl⟩) observe
  rw [standalone_everywhere_dag_count_peeling, int_prefix_sum_head, zero, Int.zero_add]
  rw [List.range'_eq_map_range, List.map_map]
  rw [standalone_everywhere_bell_range_fin_sum]
  change IntPrefixSum n _ = IntPrefixSum n _
  apply int_prefix_sum_congr
  intro j bounded
  dsimp only [Function.comp_def]
  rw [standalone_everywhere_bell_range_fin_sum]
  rw [Nat.add_comm 1 j]
  change IntPrefixSum (j + 1 + 1) (fun i => standaloneEverywhereDAGCountTerm n (j + 1) i observe) =
    IntPrefixSum (j + 1 + 1) (fun i => if standaloneEverywhereDAGSkip n (j + 1) i then 0 else
      standaloneEverywhereDAGCountTerm n (j + 1) i observe)
  apply int_prefix_sum_congr
  intro i indexBound
  by_cases skipped : standaloneEverywhereDAGSkip n (j + 1) i
  · rw [ite_eq_left skipped]
    exact standalone_everywhere_dag_count_term_skipped n (j + 1) i (by omega) (by omega) skipped observe
  · rw [ite_eq_right skipped]

theorem standalone_everywhere_dag_count_zero (observe : Nat × Nat → Int) :
    standaloneEverywhereDAGCountObservation 0 observe = observe (0, 0) := by
  unfold standaloneEverywhereDAGCountObservation
  rw [int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero,
    int_prefix_sum_head, int_prefix_sum_zero, Int.add_zero,
    dag_source_sink_table_zero, ite_eq_left (show 0 = 0 ∧ 0 = 0 from ⟨rfl, rfl⟩), Int.one_mul]

end ReducibleFlow.Formal


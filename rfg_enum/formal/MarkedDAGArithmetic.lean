module
public import MarkedDAGSourcePeeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem marked_dag_positive_indegree_all_sources (vertices : FiniteListing V) (r : V) (k l d o : Nat)
    (positive : 0 < d) (wide : vertices.elements.length ≤ k) :
    MarkedDAGSourceSinkCount vertices r k l d o = 0 := by
  apply cardinality_empty
  intro graph
  have bound := selection_size_bound vertices.elements (Source graph.val.val.val)
  have count := graph.property.1
  have full : selectionSize vertices.elements (Source graph.val.val.val) = vertices.elements.length := by omega
  have source := (selection_size_full_iff vertices (Source graph.val.val.val)).mp full r
  have zero := (graph_in_degree_zero_iff_source vertices graph.val.val.val r).mpr source
  rw [graph.property.2.2.1] at zero
  omega

theorem marked_dag_source_sink_number_invalid (n k l d o : Nat)
    (bad : k = 0 ∨ l = 0 ∨ n + 1 < k ∨ n + 1 < l ∨ n + 1 < d ∨ n + 1 < o ∨ d < o) :
    MarkedDAGSourceSinkNumber (n + 1) k l d o = 0 := by
  change MarkedDAGSourceSinkCount (optionListing (finListing n)) none k l d o = 0
  have size : (optionListing (finListing n)).elements.length = n + 1 := by rw [option_listing_size, fin_listing_length]
  rcases bad with noSources | noSinks | largeSources | largeSinks | largeInDegree | largeMonopoly | excess
  · rw [noSources, marked_dag_no_sources]
  · rw [noSinks, marked_dag_no_sinks]
  · apply marked_dag_source_sink_count_above_bound
    rw [size]
    exact Or.inl largeSources
  · apply marked_dag_source_sink_count_above_bound
    rw [size]
    exact Or.inr (Or.inl largeSinks)
  · apply marked_dag_source_sink_count_above_bound
    rw [size]
    exact Or.inr (Or.inr (Or.inl largeInDegree))
  · apply marked_dag_source_sink_count_above_bound
    rw [size]
    exact Or.inr (Or.inr (Or.inr largeMonopoly))
  · exact marked_dag_excess_monopoly _ none k l d o excess

theorem marked_dag_source_sink_number_positive_all_sources (n k l d o : Nat)
    (positive : 0 < d) (wide : n + 1 ≤ k) :
    MarkedDAGSourceSinkNumber (n + 1) k l d o = 0 := by
  change MarkedDAGSourceSinkCount (optionListing (finListing n)) none k l d o = 0
  apply marked_dag_positive_indegree_all_sources _ none k l d o positive
  rw [option_listing_size, fin_listing_length]
  exact wide

def markedDAGSourceSinkTable : Nat → Nat → Nat → Nat → Nat → Int
  | 0, _, _, _, _ => 0
  | n + 1, k, l, d, o =>
      if k = 0 ∨ l = 0 ∨ n + 1 < k ∨ n + 1 < l ∨ n + 1 < d ∨ n + 1 < o ∨ d < o then 0 else
      if d = 0 then dagSourceSinkTable n (k - 1) (l - 1) else
      if n + 1 ≤ k then 0 else
      (Binomial n k : Int) *
        IntPrefixSum (n + 1 - k + 1) (fun m => IntPrefixSum (n + 1 - k + 1) (fun s =>
          IntPrefixSum (n + 1 - k + 1) (fun e => IntPrefixSum (n + 1 - k + 1) (fun v =>
            markedDAGSourceSinkTable (n + 1 - k) m s e v *
              IntPrefixSum (k + 1) (fun i => (Binomial k i : Int) *
                IntPrefixSum (k + 1) (fun h => IntPrefixSum (k + 1) (fun j =>
                  (if e = 0 → 0 < h then markedShootingKernel (k - i) (m - (if e = 0 then 1 else 0))
                    ((n + 1 - k - 1) - (m - (if e = 0 then 1 else 0))) h j else 0) *
                      (if i + s = l ∧ h + e = d ∧ j + v = o then (1 : Int) else 0))))))))
termination_by n => n
decreasing_by all_goals omega

theorem marked_dag_source_sink_table_exact (n k l d o : Nat) :
    markedDAGSourceSinkTable n k l d o = (MarkedDAGSourceSinkNumber n k l d o : Int) := by
  induction n using Nat.strongRecOn generalizing k l d o with
  | ind n ih =>
    cases n with
    | zero => rw [markedDAGSourceSinkTable, MarkedDAGSourceSinkNumber]; rfl
    | succ n =>
      rw [markedDAGSourceSinkTable]
      by_cases bad : k = 0 ∨ l = 0 ∨ n + 1 < k ∨ n + 1 < l ∨ n + 1 < d ∨ n + 1 < o ∨ d < o
      · rw [if_pos bad, marked_dag_source_sink_number_invalid n k l d o bad]
        rfl
      · rw [if_neg bad]
        by_cases zero : d = 0
        · have noMonopoly : o = 0 := by omega
          rw [if_pos zero, zero, noMonopoly, marked_dag_source_sink_number_zero_indegree n k l,
            if_pos (by omega), dag_source_sink_table_exact]
        · rw [if_neg zero]
          by_cases wide : n + 1 ≤ k
          · rw [if_pos wide, marked_dag_source_sink_number_positive_all_sources n k l d o (by omega) wide]
            rfl
          · rw [if_neg wide, marked_dag_source_sink_number_positive_recurrence n k l d o (by omega) (by omega)]
            unfold markedSourceLayerNumericWeight
            apply congrArg (fun value : Int => (Binomial n k : Int) * value)
            apply int_prefix_sum_congr
            intro m _
            apply int_prefix_sum_congr
            intro s _
            apply int_prefix_sum_congr
            intro e _
            apply int_prefix_sum_congr
            intro v _
            rw [ih (n + 1 - k) (by omega) m s e v]

theorem marked_dag_source_sink_table_nonnegative (n k l d o : Nat) :
    0 ≤ markedDAGSourceSinkTable n k l d o := by
  rw [marked_dag_source_sink_table_exact]
  omega

theorem marked_dag_source_sink_table_zero (k l d o : Nat) :
    markedDAGSourceSinkTable 0 k l d o = 0 := by rw [markedDAGSourceSinkTable]

theorem marked_dag_source_sink_table_one (k l d o : Nat) :
    markedDAGSourceSinkTable 1 k l d o = if k = 1 ∧ l = 1 ∧ d = 0 ∧ o = 0 then 1 else 0 := by
  rw [marked_dag_source_sink_table_exact, marked_dag_source_sink_number_one]
  by_cases present : k = 1 ∧ l = 1 ∧ d = 0 ∧ o = 0
  · rw [if_pos present, if_pos present]
    rfl
  · rw [if_neg present, if_neg present]
    rfl

end ReducibleFlow.Formal


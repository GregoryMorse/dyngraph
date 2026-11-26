module
public import StandaloneValidHeaderFMMMarkedIsolatedCount

@[expose] public section

/-! Actual m3 marked-remainder i sum and original source-layer graph count.
The whole fresh count/cache induction remains separate. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_fmm_marked_remainder_layer_native (n k : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    IntPrefixSum (k + 1) (fun i => standaloneValidHeaderFMMMarkedCountObservation (n - k)
      (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key observe)) =
      (Binomial (n - 1) k : Int) * markedSourceLayerNumericWeight k (n - k)
        (fun l d o => observe (k, l, d, o)) := by
  unfold standaloneValidHeaderFMMMarkedCountObservation
    standaloneValidHeaderFMMMarkedRemainderNativeObservation markedSourceLayerNumericWeight
  conv => lhs; rw [int_prefix_sum_exchange]
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro m _
  conv => lhs; rw [int_prefix_sum_exchange]
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro l _
  conv => lhs; rw [int_prefix_sum_exchange]
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro e _
  conv => lhs; rw [int_prefix_sum_exchange]
  rw [← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro v _
  rw [← marked_dag_source_sink_table_exact, ← Int.mul_assoc, ← int_prefix_sum_mul_left]
  apply int_prefix_sum_congr
  intro i _
  dsimp only
  have sink : l + i = i + l := Nat.add_comm _ _
  have degree (dh : Nat) : e + dh = dh + e := Nat.add_comm _ _
  have only (ro : Nat) : v + ro = ro + v := Nat.add_comm _ _
  simp only [sink, degree, only, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem standalone_valid_header_fmm_marked_empty_rows_required (mcov free dh ro : Nat)
    (positive : 0 < mcov) : markedShootingKernel 0 mcov free dh ro = 0 := by
  by_cases hit : 0 < dh
  · exact marked_shooting_kernel_above_bound 0 mcov free dh ro (Or.inl hit)
  · have zero : dh = 0 := by omega
    subst dh
    by_cases only : 0 < ro
    · exact marked_shooting_kernel_above_bound 0 mcov free 0 ro (Or.inr only)
    · have zero : ro = 0 := by omega
      subst ro
      unfold markedShootingKernel
      rw [Nat.sub_self, refined_shooting_kernel_exact, coverage_lift_no_sources_required free mcov positive]
      simp

theorem standalone_valid_header_fmm_marked_all_isolated_cell_zero (t m l e v dh ro : Nat) :
    markedDAGSourceSinkTable t m l e v *
      (if e = 0 → 0 < dh then markedShootingKernel 0 (m - if e = 0 then 1 else 0)
        ((t - 1) - (m - if e = 0 then 1 else 0)) dh ro else 0) = 0 := by
  by_cases zero : markedDAGSourceSinkTable t m l e v = 0
  · rw [zero, Int.zero_mul]
  · have positive : 0 < markedDAGSourceSinkTable t m l e v := by
      have nonnegative := marked_dag_source_sink_table_nonnegative t m l e v
      omega
    have bounds := standalone_valid_header_fmm_marked_native_source_bounds t m l e v positive
    by_cases allowed : e = 0 → 0 < dh
    · rw [ite_eq_left allowed]
      by_cases source : e = 0
      · have hit := allowed source
        rw [marked_shooting_kernel_above_bound 0 _ _ dh ro (Or.inl hit), Int.mul_zero]
      · simp only [ite_eq_right source, Nat.sub_zero]
        rw [standalone_valid_header_fmm_marked_empty_rows_required m (t - 1 - m) dh ro bounds.1,
          Int.mul_zero]
    · rw [ite_eq_right allowed, Int.mul_zero]

theorem standalone_valid_header_fmm_marked_remainder_all_isolated_zero (n k : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedCountObservation (n - k)
      (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k k key observe) = 0 := by
  unfold standaloneValidHeaderFMMMarkedCountObservation standaloneValidHeaderFMMMarkedRemainderNativeObservation
  have terms (m l e v : Nat) : markedDAGSourceSinkTable (n - k) m l e v *
      ((Binomial (n - 1) k : Int) * (Binomial k k : Int) *
        IntPrefixSum (k + 1) (fun dh => IntPrefixSum (k + 1) (fun ro =>
          (if e = 0 → 0 < dh then markedShootingKernel (k - k) (m - if e = 0 then 1 else 0)
            ((n - k - 1) - (m - if e = 0 then 1 else 0)) dh ro else 0) *
          observe (k, l + k, e + dh, v + ro)))) = 0 := by
    have rows : markedDAGSourceSinkTable (n - k) m l e v *
        IntPrefixSum (k + 1) (fun dh => IntPrefixSum (k + 1) (fun ro =>
          (if e = 0 → 0 < dh then markedShootingKernel 0 (m - if e = 0 then 1 else 0)
            ((n - k - 1) - (m - if e = 0 then 1 else 0)) dh ro else 0) *
          observe (k, l + k, e + dh, v + ro))) = 0 := by
      rw [← int_prefix_sum_mul_left]
      have inner (dh : Nat) : markedDAGSourceSinkTable (n - k) m l e v *
          IntPrefixSum (k + 1) (fun ro =>
            (if e = 0 → 0 < dh then markedShootingKernel 0 (m - if e = 0 then 1 else 0)
              ((n - k - 1) - (m - if e = 0 then 1 else 0)) dh ro else 0) *
            observe (k, l + k, e + dh, v + ro)) = 0 := by
        rw [← int_prefix_sum_mul_left]
        simp only [← Int.mul_assoc, standalone_valid_header_fmm_marked_all_isolated_cell_zero,
          Int.zero_mul, int_prefix_sum_constant_zero]
      simp only [inner, int_prefix_sum_constant_zero]
    rw [Nat.sub_self]
    rw [Int.mul_left_comm (markedDAGSourceSinkTable (n - k) m l e v)
      ((Binomial (n - 1) k : Int) * (Binomial k k : Int)), rows, Int.mul_zero]
  simp only [terms, int_prefix_sum_constant_zero]

theorem standalone_valid_header_fmm_marked_remainder_guarded_layer_native (n k : Nat)
    (smaller : k < n) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    ((List.range (k + 1)).map (fun i =>
      if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
        standaloneValidHeaderFMMMarkedCountObservation (n - k)
          (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key observe))).sum =
      (Binomial (n - 1) k : Int) * markedSourceLayerNumericWeight k (n - k)
        (fun l d o => observe (k, l, d, o)) := by
  rw [standalone_everywhere_bell_range_fin_sum]
  change IntPrefixSum (k + 1) (fun i =>
    if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
      standaloneValidHeaderFMMMarkedCountObservation (n - k)
        (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key observe)) = _
  rw [← standalone_valid_header_fmm_marked_remainder_layer_native n k observe]
  apply int_prefix_sum_congr
  intro i _
  by_cases skip : standaloneValidHeaderFMMMarkedSkip n k i
  · have same : i = k := by
      unfold standaloneValidHeaderFMMMarkedSkip at skip
      omega
    subst i
    rw [ite_eq_left skip, standalone_valid_header_fmm_marked_remainder_all_isolated_zero]
  · rw [ite_eq_right skip]

theorem standalone_valid_header_fmm_marked_remainder_layer_literal_count (n k l d o : Nat)
    (smaller : k < n) (positive : 0 < d) :
    ((List.range (k + 1)).map (fun i =>
      if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
        standaloneValidHeaderFMMMarkedCountObservation (n - k)
          (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key
            (fun result => if result.2.1 = l ∧ result.2.2.1 = d ∧ result.2.2.2 = o then 1 else 0)))).sum =
      (MarkedDAGSourceSinkNumber n k l d o : Int) := by
  rw [standalone_valid_header_fmm_marked_remainder_guarded_layer_native n k smaller]
  have original := marked_dag_source_sink_number_positive_recurrence (n - 1) k l d o positive (by omega)
  have size : n - 1 + 1 = n := by omega
  rw [size] at original
  exact original.symm

end ReducibleFlow.Formal


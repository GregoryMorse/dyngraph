module
public import StandaloneValidHeaderFMMMarkedSchedule

@[expose] public section

/-! Actual m3 isolated-marked-source layer: the i>=1 shift and literal
skip guard preserve the original graph count at every size. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMMarkedIsolatedObservation (n k i : Nat)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) : Int :=
  standaloneEverywhereDAGCountObservation (n - k) (fun key =>
    (Binomial (n - 1) (k - 1) : Int) * (Binomial (k - 1) (i - 1) : Int) *
      refinedShootingKernel (k - i) key.1 (n - k - key.1) * observe (k, key.2 + i, 0, 0))

theorem standalone_valid_header_fmm_marked_isolated_shift (n k j : Nat)
    (positive : 1 ≤ k) (bounded : k ≤ n)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedIsolatedObservation n k (j + 1) observe =
      standaloneEverywhereDAGCountTerm (n - 1) (k - 1) j
        (fun key => observe (k, key.2 + 1, 0, 0)) := by
  have size : n - 1 - (k - 1) = n - k := by omega
  have active : k - 1 - j = k - (j + 1) := by omega
  unfold standaloneValidHeaderFMMMarkedIsolatedObservation standaloneEverywhereDAGCountTerm
  rw [size, active]
  apply congrArg (standaloneEverywhereDAGCountObservation (n - k))
  funext key
  simp only [Nat.add_sub_cancel, standalone_everywhere_shoot_kernel, Nat.add_assoc]

theorem standalone_valid_header_fmm_marked_isolated_skipped (n k i : Nat)
    (positive : 1 ≤ k) (bounded : k ≤ n) (isolated : 1 ≤ i) (index : i ≤ k)
    (skip : standaloneValidHeaderFMMMarkedSkip n k i)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedIsolatedObservation n k i observe = 0 := by
  have shift : i = (i - 1) + 1 := by omega
  rw [shift, standalone_valid_header_fmm_marked_isolated_shift n k (i - 1) positive bounded]
  apply standalone_everywhere_dag_count_term_skipped
  · omega
  · omega
  · unfold standaloneValidHeaderFMMMarkedSkip at skip
    unfold standaloneEverywhereDAGSkip
    omega

theorem standalone_valid_header_fmm_marked_isolated_layer_native (n k : Nat)
    (positive : 1 ≤ k) (bounded : k ≤ n)
    (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    ((List.range (k + 1)).map (fun i =>
      if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
        if 1 ≤ i then standaloneValidHeaderFMMMarkedIsolatedObservation n k i observe else 0)).sum =
      (Binomial (n - 1) (k - 1) : Int) * dagSourceLayerNumericWeight (k - 1) (n - k)
        (fun l => observe (k, l + 1, 0, 0)) := by
  rw [standalone_everywhere_bell_range_fin_sum]
  change IntPrefixSum (k + 1) (fun i =>
    if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
      if 1 ≤ i then standaloneValidHeaderFMMMarkedIsolatedObservation n k i observe else 0) = _
  rw [int_prefix_sum_head]
  have head : (if standaloneValidHeaderFMMMarkedSkip n k 0 then (0 : Int) else
      if 1 ≤ 0 then standaloneValidHeaderFMMMarkedIsolatedObservation n k 0 observe else 0) = 0 := by
    split <;> simp
  rw [head, Int.zero_add]
  have terms : IntPrefixSum k (fun j =>
      if standaloneValidHeaderFMMMarkedSkip n k (j + 1) then 0 else
        if 1 ≤ j + 1 then standaloneValidHeaderFMMMarkedIsolatedObservation n k (j + 1) observe else 0) =
      IntPrefixSum k (fun j => standaloneEverywhereDAGCountTerm (n - 1) (k - 1) j
        (fun key => observe (k, key.2 + 1, 0, 0))) := by
    apply int_prefix_sum_congr
    intro j small
    rw [ite_eq_left (by omega : 1 ≤ j + 1)]
    by_cases skip : standaloneValidHeaderFMMMarkedSkip n k (j + 1)
    · rw [ite_eq_left skip]
      exact ((standalone_valid_header_fmm_marked_isolated_shift n k j positive bounded observe).symm.trans
        (standalone_valid_header_fmm_marked_isolated_skipped n k (j + 1) positive bounded
          (by omega) (by omega) skip observe)).symm
    · rw [ite_eq_right skip, standalone_valid_header_fmm_marked_isolated_shift n k j positive bounded]
  rw [terms]
  have width : k = (k - 1) + 1 := by omega
  have layer := standalone_everywhere_dag_count_layer (n - 1) (k - 1)
    (fun key => observe (k, key.2 + 1, 0, 0))
  have size : n - 1 - (k - 1) = n - k := by omega
  rw [← width, size] at layer
  exact layer

theorem standalone_valid_header_fmm_marked_isolated_layer_literal_count (n k l : Nat)
    (positive : 1 ≤ k) (bounded : k ≤ n) :
    ((List.range (k + 1)).map (fun i =>
      if standaloneValidHeaderFMMMarkedSkip n k i then 0 else if 1 ≤ i then
        standaloneValidHeaderFMMMarkedIsolatedObservation n k i
          (fun key => if key.2.1 = l + 1 then 1 else 0) else 0)).sum =
      (MarkedDAGSourceSinkNumber n k (l + 1) 0 0 : Int) := by
  rw [standalone_valid_header_fmm_marked_isolated_layer_native n k positive bounded]
  have original := marked_dag_zero_indegree_source_recurrence (n - 1) (k - 1) l (by omega)
  have parent : n - 1 + 1 = n := by omega
  have first : k - 1 + 1 = k := by omega
  have child : n - 1 - (k - 1) = n - k := by omega
  rw [parent, first, child] at original
  simpa only [Nat.add_right_cancel_iff] using original.symm

theorem standalone_valid_header_fmm_marked_isolated_whole_observation (n : Nat)
    (positive : 0 < n) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    (((List.range n).map (fun k => k + 1)).map (fun k =>
      ((List.range (k + 1)).map (fun i =>
        if standaloneValidHeaderFMMMarkedSkip n k i then 0 else
          if 1 ≤ i then standaloneValidHeaderFMMMarkedIsolatedObservation n k i observe else 0)).sum)).sum =
      standaloneEverywhereDAGCountObservation (n - 1)
        (fun key => observe (key.1 + 1, key.2 + 1, 0, 0)) := by
  rw [List.map_map, standalone_everywhere_bell_range_fin_sum]
  change IntPrefixSum n (fun j =>
    ((List.range (j + 1 + 1)).map (fun i =>
      if standaloneValidHeaderFMMMarkedSkip n (j + 1) i then 0 else
        if 1 ≤ i then standaloneValidHeaderFMMMarkedIsolatedObservation n (j + 1) i observe else 0)).sum) = _
  rw [standalone_everywhere_dag_count_peeling]
  have width : n - 1 + 1 = n := by omega
  rw [width]
  apply int_prefix_sum_congr
  intro j small
  rw [standalone_valid_header_fmm_marked_isolated_layer_native n (j + 1) (by omega) (by omega)]
  have layer := standalone_everywhere_dag_count_layer (n - 1) j
    (fun key => observe (key.1 + 1, key.2 + 1, 0, 0))
  have size : n - (j + 1) = n - 1 - j := by omega
  simpa only [Nat.add_sub_cancel, size] using layer.symm

theorem standalone_valid_header_fmm_marked_remainder_zero_indegree_observation (n k i : Nat)
    (key : StandaloneValidHeaderFMMMarkedKey) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key
      (fun result => if result.2.2.1 = 0 then observe result else 0) = 0 := by
  unfold standaloneValidHeaderFMMMarkedRemainderNativeObservation
  have terms (dh ro : Nat) :
      (if key.2.2.1 = 0 → 0 < dh then markedShootingKernel (k - i)
        (key.1 - if key.2.2.1 = 0 then 1 else 0)
        ((n - k - 1) - (key.1 - if key.2.2.1 = 0 then 1 else 0)) dh ro else 0) *
      (if key.2.2.1 + dh = 0 then observe (k, key.2.1 + i, key.2.2.1 + dh, key.2.2.2 + ro) else 0) = 0 := by
    by_cases zero : key.2.2.1 + dh = 0
    · have noHit : ¬ (key.2.2.1 = 0 → 0 < dh) := by omega
      rw [ite_eq_right noHit, Int.zero_mul]
    · rw [ite_eq_right zero, Int.mul_zero]
  simp only [terms, int_prefix_sum_constant_zero, Int.mul_zero]

theorem standalone_valid_header_fmm_marked_fresh_zero_indegree_observation (n : Nat)
    (positive : 0 < n) (observe : StandaloneValidHeaderFMMMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedFreshObservation n
      (fun key => if key.2.2.1 = 0 then observe key else 0) =
      standaloneEverywhereDAGCountObservation (n - 1)
        (fun key => observe (key.1 + 1, key.2 + 1, 0, 0)) := by
  by_cases one : n = 1
  · subst n
    simp only [standaloneValidHeaderFMMMarkedFreshObservation, ite_true, Nat.sub_self,
      standalone_everywhere_dag_count_zero, Nat.zero_add]
  · unfold standaloneValidHeaderFMMMarkedFreshObservation
    rw [ite_eq_right one]
    rw [← standalone_valid_header_fmm_marked_isolated_whole_observation n positive observe]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    unfold standaloneValidHeaderFMMMarkedStepObservation
    by_cases skip : standaloneValidHeaderFMMMarkedSkip n k i
    · simp only [ite_eq_left skip]
    · rw [ite_eq_right skip, ite_eq_right skip]
      have remainder : (if k < n then standaloneValidHeaderFMMMarkedCountObservation (n - k)
          (fun key => standaloneValidHeaderFMMMarkedRemainderNativeObservation n k i key
            (fun result => if result.2.2.1 = 0 then observe result else 0)) else 0) = 0 := by
        split
        · unfold standaloneValidHeaderFMMMarkedCountObservation
          simp only [standalone_valid_header_fmm_marked_remainder_zero_indegree_observation,
            Int.mul_zero, int_prefix_sum_constant_zero]
        · rfl
      rw [remainder, Int.add_zero]
      by_cases isolated : 1 ≤ i
      · simp only [ite_eq_left isolated, standaloneValidHeaderFMMMarkedIsolatedObservation, ite_true]
      · simp only [ite_eq_right isolated]

end ReducibleFlow.Formal


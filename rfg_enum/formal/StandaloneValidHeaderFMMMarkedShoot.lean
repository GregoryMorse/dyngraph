module
public import StandaloneValidHeaderFMMASharedHistories
public import MarkedDAGArithmetic

@[expose] public section

/-! Literal _fmm_shootM, marked remainder target coordinates and its actual
bounded dh/ro loops. All native marked-sink statistics count actual DAGs. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMMarkedShoot (p mcov free dh ro : Nat) : Int :=
  (Binomial p dh : Int) * (Binomial dh ro : Int) *
    ((List.range (mcov + 1)).map (fun v => (-1 : Int) ^ (mcov - v) * (Binomial mcov v : Int) *
      (((1 : Nat) <<< (v + free) : Int) - 1) ^ (p - ro))).sum

theorem standalone_valid_header_fmm_marked_shoot_kernel (p mcov free dh ro : Nat) :
    standaloneValidHeaderFMMMarkedShoot p mcov free dh ro = markedShootingKernel p mcov free dh ro := by
  change (Binomial p dh : Int) * (Binomial dh ro : Int) * standaloneEverywhereShoot (p - ro) mcov free = _
  rw [standalone_everywhere_shoot_kernel]
  rfl

theorem standalone_valid_header_fmm_marked_shoot_literal_count (p mcov free dh ro : Nat) :
    standaloneValidHeaderFMMMarkedShoot p mcov free dh ro = (MarkedShootingNumber p mcov free dh ro : Int) := by
  rw [standalone_valid_header_fmm_marked_shoot_kernel, marked_shooting_kernel_exact]

theorem standalone_valid_header_fmm_marked_shoot_source_exponent (p dh ro : Nat)
    (hitBound : dh ≤ p) (onlyBound : ro ≤ dh) : (p : Int) - (ro : Int) = ((p - ro : Nat) : Int) := by omega

theorem standalone_valid_header_fmm_marked_native_source_bounds (t m l e o : Nat)
    (positive : 0 < markedDAGSourceSinkTable t m l e o) :
    0 < m ∧ m ≤ t ∧ (0 < e → m < t) := by
  cases t with
  | zero => rw [marked_dag_source_sink_table_zero] at positive; omega
  | succ t =>
    rw [marked_dag_source_sink_table_exact] at positive
    have nonzero : MarkedDAGSourceSinkNumber (t + 1) m l e o ≠ 0 := by omega
    have sourcePositive : 0 < m := by
      by_cases zero : m = 0
      · exact False.elim (nonzero (marked_dag_source_sink_number_invalid t m l e o (Or.inl zero)))
      · omega
    have bounded : m ≤ t + 1 := by
      by_cases bounded : m ≤ t + 1
      · exact bounded
      · exact False.elim (nonzero (marked_dag_source_sink_number_invalid t m l e o
          (Or.inr (Or.inr (Or.inl (by omega))))))
    refine ⟨sourcePositive, bounded, ?_⟩
    intro indegreePositive
    by_cases small : m < t + 1
    · exact small
    · exact False.elim (nonzero (marked_dag_source_sink_number_positive_all_sources t m l e o indegreePositive (by omega)))

theorem standalone_valid_header_fmm_marked_remainder_coordinates (t m l e o : Nat)
    (positive : 0 < markedDAGSourceSinkTable t m l e o) :
    let mcov := m - (if e = 0 then 1 else 0)
    let free := t - m - (if e = 0 then 0 else 1)
    free = (t - 1) - mcov ∧
      (m : Int) - (if e = 0 then 1 else 0) = (mcov : Int) ∧
      (t : Int) - (m : Int) - (if e = 0 then 0 else 1) = (free : Int) := by
  have bounds := standalone_valid_header_fmm_marked_native_source_bounds t m l e o positive
  dsimp only
  by_cases source : e = 0
  · simp only [ite_eq_left source]
    omega
  · simp only [ite_eq_right source]
    have strict := bounds.2.2 (by omega)
    omega

def standaloneValidHeaderFMMMarkedHitRows (p mcov free e : Nat) (value : Nat → Nat → Int) : Int :=
  (((List.range (p + 1 - (if e = 0 then 1 else 0))).map
    (fun i => (if e = 0 then 1 else 0) + i)).map (fun dh =>
      ((List.range (dh + 1)).map (fun ro => standaloneValidHeaderFMMMarkedShoot p mcov free dh ro * value dh ro)).sum)).sum

theorem standalone_valid_header_fmm_marked_only_loop (p mcov free dh bound : Nat) (small : dh ≤ bound)
    (value : Nat → Int) :
    ((List.range (dh + 1)).map (fun ro => standaloneValidHeaderFMMMarkedShoot p mcov free dh ro * value ro)).sum =
      IntPrefixSum (bound + 1) (fun ro => markedShootingKernel p mcov free dh ro * value ro) := by
  rw [← standalone_cfg_prefix_as_range]
  have terms : IntPrefixSum (dh + 1) (fun ro => standaloneValidHeaderFMMMarkedShoot p mcov free dh ro * value ro) =
      IntPrefixSum (dh + 1) (fun ro => markedShootingKernel p mcov free dh ro * value ro) := by
    apply int_prefix_sum_congr
    intro ro _
    rw [standalone_valid_header_fmm_marked_shoot_kernel]
  rw [terms]
  apply Eq.symm
  apply int_prefix_sum_truncate _ _ _ (by omega)
  intro ro lower _
  rw [marked_shooting_kernel_above_bound p mcov free dh ro (Or.inr (by omega)), Int.zero_mul]

theorem standalone_valid_header_fmm_marked_hit_loops_native (p mcov free e : Nat)
    (value : Nat → Nat → Int) : standaloneValidHeaderFMMMarkedHitRows p mcov free e value =
      IntPrefixSum (p + 1) (fun dh => IntPrefixSum (p + 1) (fun ro =>
        (if e = 0 → 0 < dh then markedShootingKernel p mcov free dh ro else 0) * value dh ro)) := by
  unfold standaloneValidHeaderFMMMarkedHitRows
  by_cases source : e = 0
  · simp only [ite_eq_left source, Nat.add_sub_cancel, List.map_map, Function.comp_def]
    rw [← standalone_cfg_prefix_as_range, int_prefix_sum_head]
    have zero : IntPrefixSum (p + 1) (fun ro =>
        (if e = 0 → 0 < 0 then markedShootingKernel p mcov free 0 ro else 0) * value 0 ro) = 0 := by
      simp only [source, true_implies, Nat.lt_irrefl, ite_false, Int.zero_mul, int_prefix_sum_constant_zero]
    rw [zero, Int.zero_add]
    apply int_prefix_sum_congr
    intro i bound
    have valid : e = 0 → 0 < i + 1 := fun _ => Nat.zero_lt_succ i
    simp only [ite_eq_left valid]
    have same : 1 + i = i + 1 := Nat.add_comm _ _
    simpa only [same] using standalone_valid_header_fmm_marked_only_loop p mcov free (1 + i) p (by omega) (value (1 + i))
  · simp only [ite_eq_right source, Nat.sub_zero, Nat.zero_add, List.map_map, Function.comp_def]
    rw [← standalone_cfg_prefix_as_range]
    apply int_prefix_sum_congr
    intro dh bound
    have valid : e = 0 → 0 < dh := fun false => False.elim (source false)
    simp only [ite_eq_left valid]
    exact standalone_valid_header_fmm_marked_only_loop p mcov free dh p (by omega) _

theorem standalone_valid_header_fmm_marked_literal_loop_bounds (p e dh ro : Nat)
    (hit : dh ∈ (List.range (p + 1 - (if e = 0 then 1 else 0))).map
      (fun i => (if e = 0 then 1 else 0) + i)) (only : ro ∈ List.range (dh + 1)) :
    ro ≤ dh ∧ dh ≤ p ∧ (p : Int) - (ro : Int) = ((p - ro : Nat) : Int) := by
  obtain ⟨i, small, equal⟩ := List.mem_map.mp hit
  have index := List.mem_range.mp small
  have onlyBound := List.mem_range.mp only
  by_cases source : e = 0
  · simp only [ite_eq_left source] at index equal
    omega
  · simp only [ite_eq_right source] at index equal
    omega

theorem standalone_valid_header_fmm_marked_hit_loops_outer_bound (p bound mcov free e : Nat)
    (small : p ≤ bound) (value : Nat → Nat → Int) :
    standaloneValidHeaderFMMMarkedHitRows p mcov free e value =
      IntPrefixSum (bound + 1) (fun dh => IntPrefixSum (bound + 1) (fun ro =>
        (if e = 0 → 0 < dh then markedShootingKernel p mcov free dh ro else 0) * value dh ro)) := by
  rw [standalone_valid_header_fmm_marked_hit_loops_native]
  have outer : IntPrefixSum (bound + 1) (fun dh => IntPrefixSum (bound + 1) (fun ro =>
      (if e = 0 → 0 < dh then markedShootingKernel p mcov free dh ro else 0) * value dh ro)) =
      IntPrefixSum (p + 1) (fun dh => IntPrefixSum (bound + 1) (fun ro =>
        (if e = 0 → 0 < dh then markedShootingKernel p mcov free dh ro else 0) * value dh ro)) := by
    apply int_prefix_sum_truncate _ _ _ (by omega)
    intro dh lower _
    have zero : ∀ ro, (if e = 0 → 0 < dh then markedShootingKernel p mcov free dh ro else 0) * value dh ro = 0 := by
      intro ro
      by_cases allowed : e = 0 → 0 < dh
      · rw [ite_eq_left allowed, marked_shooting_kernel_above_bound p mcov free dh ro (Or.inl (by omega)), Int.zero_mul]
      · rw [ite_eq_right allowed, Int.zero_mul]
    simp only [zero, int_prefix_sum_constant_zero]
  rw [outer]
  apply int_prefix_sum_congr
  intro dh dhBound
  apply Eq.symm
  apply int_prefix_sum_truncate _ _ _ (by omega)
  intro ro lower _
  by_cases allowed : e = 0 → 0 < dh
  · rw [ite_eq_left allowed, marked_shooting_kernel_above_bound p mcov free dh ro (Or.inr (by omega)), Int.zero_mul]
  · rw [ite_eq_right allowed, Int.zero_mul]

end ReducibleFlow.Formal


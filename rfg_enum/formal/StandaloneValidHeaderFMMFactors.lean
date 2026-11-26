module
public import StandaloneValidHeaderFMMSSD
public import FlatMarkedShellNativeProduct

@[expose] public section

/-! Actual _fmm_conefac/_fmm_yfac item observations and cache histories.
The SSD and DAG callbacks have proved whole native counts, not premises
asserting source correctness. Shared heterogeneous-state packing is separate. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_fmm_ssd_whole_native_observation (n : Nat) (positive : 0 < n)
    (observe : Nat × Nat → Int) : standaloneValidHeaderFMMSSDCountObservation n observe =
      IntPrefixSum (n + 1) (fun d => IntPrefixSum (n + 1) (fun l =>
        singleSourceSinkTable n d l * observe (d, l))) := by
  cases n with
  | zero => omega
  | succ r =>
    cases r with
    | zero => simp [standaloneValidHeaderFMMSSDCountObservation, int_prefix_sum_succ,
        int_prefix_sum_zero, singleSourceSinkTable]
    | succ r =>
      rw [standalone_valid_header_fmm_ssd_count_native]
      have sinkTail : ∀ d, IntPrefixSum (r + 2 + 1) (fun l =>
          singleSourceSinkTable (r + 2) d l * observe (d, l)) =
          IntPrefixSum (r + 2) (fun l => singleSourceSinkTable (r + 2) d l * observe (d, l)) := by
        intro d
        rw [int_prefix_sum_succ,
          standalone_valid_header_fmm_ssd_native_outside r d (r + 2) (Or.inr (Nat.le_refl _)),
          Int.zero_mul, Int.add_zero]
      have degreeTail : IntPrefixSum (r + 2) (fun l =>
          singleSourceSinkTable (r + 2) (r + 2) l * observe (r + 2, l)) = 0 := by
        apply (int_prefix_sum_congr _ _ (fun _ => 0) ?_).trans (int_prefix_sum_constant_zero _)
        intro l _
        rw [standalone_valid_header_fmm_ssd_native_outside r (r + 2) l (Or.inl (Nat.le_refl _)), Int.zero_mul]
      change IntPrefixSum (r + 2) (fun d => IntPrefixSum (r + 2) (fun l =>
        singleSourceSinkTable (r + 2) d l * observe (d, l))) =
        IntPrefixSum (r + 2 + 1) (fun d => IntPrefixSum (r + 2 + 1) (fun l =>
          singleSourceSinkTable (r + 2) d l * observe (d, l)))
      simp only [sinkTail]
      rw [int_prefix_sum_succ (r + 2), degreeTail, Int.add_zero]

def standaloneValidHeaderFMMConeQuery (m : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Int × StandaloneValidHeaderFMMSSDState :=
  let ssd := standaloneValidHeaderFMMSSDQuery m state
  ((ssd.1.map (fun entry => entry.2 * ((1 : Nat) <<< (m - entry.1.2) : Int))).sum, ssd.2)

theorem standalone_valid_header_fmm_cone_query_models (m : Nat) (positive : 0 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMConeQuery m state).1 = flatMarkedConeNative m ∧
      StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMConeQuery m state).2 := by
  have ssd := standalone_valid_header_fmm_ssd_query_models m positive state valid
  constructor
  · change weightedTableObservation (standaloneValidHeaderFMMSSDQuery m state).1
        (fun key => ((1 : Nat) <<< (m - key.2) : Int)) = _
    rw [ssd.2.1, standalone_valid_header_fmm_ssd_whole_native_observation m positive]
    simp only [Nat.one_shiftLeft, flatMarkedConeNative]
  · exact ssd.2.2

def standaloneValidHeaderFMMYQuery (gamma pool : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Int × StandaloneValidHeaderFMMSSDState :=
  if gamma = 0 then (1, state) else
    let dag := standaloneEverywhereDAGSourceQuery gamma state.dag
    ((dag.1.map (fun entry => entry.2 * ((1 : Nat) <<< (gamma - entry.1.2) : Int) *
      ((((1 : Nat) <<< pool) - 1) ^ entry.1.1 : Nat) *
      ((1 : Nat) <<< (pool * (gamma - entry.1.1)) : Int))).sum, ⟨dag.2, state.ssd⟩)

theorem standalone_valid_header_fmm_y_observation_native (gamma pool : Nat) :
    standaloneEverywhereDAGCountObservation gamma (fun key =>
      (((1 : Nat) <<< (gamma - key.2)) * ((((1 : Nat) <<< pool) - 1) ^ key.1) *
        ((1 : Nat) <<< (pool * (gamma - key.1))) : Nat)) = (flatMarkedLimboNative gamma pool : Int) := by
  unfold standaloneEverywhereDAGCountObservation IntPrefixSum flatMarkedLimboNative NatPrefixSum
  rw [← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  rw [← sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  dsimp only
  simp only [dag_source_sink_table_exact, Int.toNat_natCast, Nat.one_shiftLeft,
    Int.natCast_mul, Int.mul_assoc]

theorem standalone_valid_header_fmm_y_query_models (gamma pool : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMYQuery gamma pool state).1 = (flatMarkedLimboNative gamma pool : Int) ∧
      StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMYQuery gamma pool state).2 := by
  by_cases empty : gamma = 0
  · subst gamma
    simp only [standaloneValidHeaderFMMYQuery, ite_true, flat_marked_limbo_native_empty, Int.natCast_one]
    exact ⟨True.intro, valid⟩
  · have dag := standalone_everywhere_dag_source_query_count_models gamma state.dag valid.1
    simp only [standaloneValidHeaderFMMYQuery, ite_eq_right empty]
    constructor
    · have observed := dag.1 (fun key =>
          (((1 : Nat) <<< (gamma - key.2)) * ((((1 : Nat) <<< pool) - 1) ^ key.1) *
            ((1 : Nat) <<< (pool * (gamma - key.1))) : Nat))
      have ordered : ((standaloneEverywhereDAGSourceQuery gamma state.dag).1.map (fun entry =>
          entry.2 * ((1 : Nat) <<< (gamma - entry.1.2) : Int) *
            ((((1 : Nat) <<< pool) - 1) ^ entry.1.1 : Nat) *
            ((1 : Nat) <<< (pool * (gamma - entry.1.1)) : Int))).sum =
          weightedTableObservation (standaloneEverywhereDAGSourceQuery gamma state.dag).1
            (fun key => (((1 : Nat) <<< (gamma - key.2)) * ((((1 : Nat) <<< pool) - 1) ^ key.1) *
              ((1 : Nat) <<< (pool * (gamma - key.1))) : Nat)) := by
        unfold weightedTableObservation
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry _
        simp only [Int.natCast_mul, Int.mul_assoc]
      rw [ordered, observed, standalone_valid_header_fmm_y_observation_native]
    · exact ⟨dag.2, valid.2⟩

end ReducibleFlow.Formal


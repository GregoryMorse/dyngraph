module
public import StandaloneValidHeaderFMMSingleSourceMarkedRows

@[expose] public section

/-! Exact source-cover kernels for the actual sm3 degree ranges and flags.
No finite prefix is substituted for this all-order identity. -/
namespace ReducibleFlow.Formal
open Classical

public theorem sm3ShiftedRange (n lower : Nat) (bounded : lower ≤ n) (weight : Nat → Int) :
    (((List.range (n - lower)).map (fun i => lower + i)).map weight).sum =
      IntPrefixSum n (fun d => if lower ≤ d then weight d else 0) := by
  have split : n = lower + (n - lower) := by omega
  conv => rhs; rw [split, int_prefix_sum_split]
  have low : IntPrefixSum lower (fun d => if lower ≤ d then weight d else 0) = 0 := by
    exact (int_prefix_sum_congr _ _ (fun _ => 0) (fun d bound => by rw [ite_eq_right (by omega)])).trans
      (int_prefix_sum_constant_zero _)
  rw [low, Int.zero_add, standalone_cfg_prefix_as_range]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [ite_eq_left (by omega)]

public theorem sm3SourceFlags (n m d l o : Nat) (positive : 0 < m)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    ([false,true].map (fun hit => ([false,true].map (fun only =>
      (markedSourceCoverKernel (n - 1) m 0 d hit only : Int) * observe (d,l,0,hit,o,only))).sum)).sum =
      (sourceCoverDegreeKernel (n - 1) m d : Int) * observe (d,l,0,true,o,decide (d = 1)) := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    marked_source_cover_kernel_source (n - 1) m d positive]
  by_cases one : d = 1 <;> simp [one]

public theorem sm3OptionalFlags (n m e d l o : Nat) (mPositive : 0 < m) (ePositive : 0 < e)
    (hit : Bool) (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    ([false,true].map (fun only => (markedSourceCoverKernel (n - 1) m e d hit only : Int) *
      observe (d,l,e,hit,o,only))).sum =
      if m + bitValue hit ≤ d then
        (Binomial (n - 2 - m) (d - m - bitValue hit) : Int) * observe (d,l,e,hit,o,false) else 0 := by
  have upper : n - 1 - 1 - m = n - 2 - m := by omega
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    marked_source_cover_kernel_optional (n - 1) m e d ePositive, upper]
  cases hit with
  | false => by_cases enough : m ≤ d <;> simp [bitValue, enough]
  | true =>
    by_cases one : d = 1
    · subst d
      have impossible : ¬ m + bitValue true ≤ 1 := by simp only [bitValue]; omega
      simp [impossible]
    · by_cases enough : m + bitValue true ≤ d <;> simp [one, enough]

theorem standalone_valid_header_fmm_sm3_row_source_cover_kernel
    (n m l e o : Nat) (mPositive : 0 < m) (bounded : m ≤ n)
    (optionalBound : 0 < e → m + 1 ≤ n)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    standaloneValidHeaderFMMSingleSourceMarkedRowWeight n (m,l,e,o) observe =
      IntPrefixSum n (fun d =>
        ([false,true].map (fun hit => ([false,true].map (fun only =>
          (markedSourceCoverKernel (n - 1) m e d hit only : Int) * observe (d,l,e,hit,o,only))).sum)).sum) := by
  by_cases source : e = 0
  · subst e
    unfold standaloneValidHeaderFMMSingleSourceMarkedRowWeight
    rw [ite_eq_left rfl]
    simp only [standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight, ite_true]
    rw [sm3ShiftedRange n m bounded]
    apply int_prefix_sum_congr
    intro d _
    rw [sm3SourceFlags n m d l o mPositive]
    unfold sourceCoverDegreeKernel
    by_cases enough : m ≤ d <;> simp [enough]
  · have ePositive : 0 < e := by omega
    have below : m + 1 ≤ n := optionalBound ePositive
    unfold standaloneValidHeaderFMMSingleSourceMarkedRowWeight
    rw [ite_eq_right source]
    have range (hit : Bool) :
        (((List.range (n - (m + bitValue hit))).map (fun i => m + bitValue hit + i)).map
          (fun d => standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight n (m,l,e,o) hit d observe)).sum =
        IntPrefixSum n (fun d => ([false,true].map (fun only =>
          (markedSourceCoverKernel (n - 1) m e d hit only : Int) * observe (d,l,e,hit,o,only))).sum) := by
      rw [sm3ShiftedRange n (m + bitValue hit) (by cases hit <;> simp only [bitValue] <;> omega)]
      apply int_prefix_sum_congr
      intro d _
      rw [sm3OptionalFlags n m e d l o mPositive ePositive hit]
      unfold standaloneValidHeaderFMMSingleSourceMarkedDegreeWeight
      rw [ite_eq_right source]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [range false, range true, ← int_prefix_sum_add]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]

public theorem sm3FiveSumExchange (n : Nat) (weight : Nat → Nat → Nat → Nat → Nat → Int) :
    IntPrefixSum n (fun m => IntPrefixSum n (fun l => IntPrefixSum n (fun e => IntPrefixSum n (fun o =>
      IntPrefixSum n (fun d => weight m l e o d))))) =
    IntPrefixSum n (fun d => IntPrefixSum n (fun l => IntPrefixSum n (fun e => IntPrefixSum n (fun o =>
      IntPrefixSum n (fun m => weight m l e o d))))) := by
  calc
    _ = IntPrefixSum n (fun l => IntPrefixSum n (fun e => IntPrefixSum n (fun o => IntPrefixSum n (fun d =>
        IntPrefixSum n (fun m => weight m l e o d))))) := by
      rw [int_prefix_sum_exchange]
      apply int_prefix_sum_congr
      intro l _
      rw [int_prefix_sum_exchange]
      apply int_prefix_sum_congr
      intro e _
      rw [int_prefix_sum_exchange]
      apply int_prefix_sum_congr
      intro o _
      exact int_prefix_sum_exchange _ _ _
    _ = _ := by
      have inner (l : Nat) :
          IntPrefixSum n (fun e => IntPrefixSum n (fun o => IntPrefixSum n (fun d =>
            IntPrefixSum n (fun m => weight m l e o d)))) =
          IntPrefixSum n (fun d => IntPrefixSum n (fun e => IntPrefixSum n (fun o =>
            IntPrefixSum n (fun m => weight m l e o d)))) := by
        have swap := int_prefix_sum_congr n _ _ (fun e _ =>
          int_prefix_sum_exchange n n (fun o d => IntPrefixSum n (fun m => weight m l e o d)))
        exact swap.trans (int_prefix_sum_exchange n n _)
      have swapped := int_prefix_sum_congr n _ _ (fun l _ => inner l)
      exact swapped.trans (int_prefix_sum_exchange n n _)

public theorem sm3ArithmeticLift (n : Nat) (large : 2 ≤ n) (d l e o : Nat) (hit only : Bool) :
    IntPrefixSum n (fun m => markedDAGSourceSinkTable (n - 1) m l e o *
      (markedSourceCoverKernel (n - 1) m e d hit only : Int)) = markedSingleSourceTable n d l e hit o only := by
  cases n with
  | zero => omega
  | succ n => cases n with
    | zero => omega
    | succ n => rfl

def standaloneValidHeaderFMMSingleSourceMarkedCountObservation (n : Nat)
    (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) : Int :=
  IntPrefixSum n (fun d => IntPrefixSum n (fun l => IntPrefixSum n (fun e => IntPrefixSum n (fun o =>
    ([false,true].map (fun hit => ([false,true].map (fun only =>
      markedSingleSourceTable n d l e hit o only * observe (d,l,e,hit,o,only))).sum)).sum))))

theorem standalone_valid_header_fmm_sm3_actual_degree_transform_WHOLE_count
    (n : Nat) (large : 2 ≤ n) (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    standaloneValidHeaderFMMMarkedCountObservation (n - 1)
      (fun key => standaloneValidHeaderFMMSingleSourceMarkedRowWeight n key observe) =
      standaloneValidHeaderFMMSingleSourceMarkedCountObservation n observe := by
  have parent : n - 1 + 1 = n := by omega
  unfold standaloneValidHeaderFMMMarkedCountObservation
  rw [parent]
  have row (m l e o : Nat) : markedDAGSourceSinkTable (n - 1) m l e o *
      standaloneValidHeaderFMMSingleSourceMarkedRowWeight n (m,l,e,o) observe =
      IntPrefixSum n (fun d => markedDAGSourceSinkTable (n - 1) m l e o *
        ([false,true].map (fun hit => ([false,true].map (fun only =>
          (markedSourceCoverKernel (n - 1) m e d hit only : Int) * observe (d,l,e,hit,o,only))).sum)).sum) := by
    by_cases zero : markedDAGSourceSinkTable (n - 1) m l e o = 0
    · simp only [zero, Int.zero_mul, int_prefix_sum_constant_zero]
    · have positive : 0 < markedDAGSourceSinkTable (n - 1) m l e o := by
        have nonnegative := marked_dag_source_sink_table_nonnegative (n - 1) m l e o
        omega
      have bounds := standalone_valid_header_fmm_marked_native_source_bounds (n - 1) m l e o positive
      rw [standalone_valid_header_fmm_sm3_row_source_cover_kernel n m l e o bounds.1 (by omega)
        (fun _ => by omega), int_prefix_sum_mul_left]
  have replaced := int_prefix_sum_congr n _ _ (fun m _ => int_prefix_sum_congr n _ _ (fun l _ =>
    int_prefix_sum_congr n _ _ (fun e _ => int_prefix_sum_congr n _ _ (fun o _ => row m l e o))))
  refine replaced.trans ((sm3FiveSumExchange n _).trans ?_)
  unfold standaloneValidHeaderFMMSingleSourceMarkedCountObservation
  apply int_prefix_sum_congr
  intro d _
  apply int_prefix_sum_congr
  intro l _
  apply int_prefix_sum_congr
  intro e _
  apply int_prefix_sum_congr
  intro o _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, Int.mul_add, int_prefix_sum_add]
  simp only [← Int.mul_assoc]
  rw [int_prefix_sum_mul_right, int_prefix_sum_mul_right, int_prefix_sum_mul_right, int_prefix_sum_mul_right,
    sm3ArithmeticLift n large, sm3ArithmeticLift n large, sm3ArithmeticLift n large, sm3ArithmeticLift n large]

theorem standalone_valid_header_fmm_sm3_actual_m3_WHOLE_count_models {Other : Type}
    (n : Nat) (large : 2 ≤ n) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 observe =
      standaloneValidHeaderFMMSingleSourceMarkedCountObservation n observe ∧
    StandaloneValidHeaderFMMJointCacheModels (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).2 := by
  have rows := standalone_valid_header_fmm_single_source_marked_actual_m3_input_observation n cache valid observe
  exact ⟨rows.1.trans (standalone_valid_header_fmm_sm3_actual_degree_transform_WHOLE_count n large observe), rows.2⟩

theorem standalone_valid_header_fmm_sm3_actual_m3_literal_cardinality_observation {Other : Type}
    (n : Nat) (large : 2 ≤ n) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMJointCacheModels cache) (observe : StandaloneValidHeaderFMMSingleSourceMarkedKey → Int) :
    weightedTableObservation (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 observe =
      IntPrefixSum n (fun d => IntPrefixSum n (fun l => IntPrefixSum n (fun e => IntPrefixSum n (fun o =>
        ([false,true].map (fun hit => ([false,true].map (fun only =>
          (MarkedSingleSourceNumber n d l e hit o only : Int) * observe (d,l,e,hit,o,only))).sum)).sum)))) ∧
    StandaloneValidHeaderFMMJointCacheModels (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).2 := by
  have model := standalone_valid_header_fmm_sm3_actual_m3_WHOLE_count_models n large cache valid observe
  simpa only [standaloneValidHeaderFMMSingleSourceMarkedCountObservation, marked_single_source_table_exact] using model

end ReducibleFlow.Formal


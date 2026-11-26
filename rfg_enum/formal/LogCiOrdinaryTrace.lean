module
public import PrimitiveLogOrdinaryModels

@[expose] public section

/-! Complete actual divisor dictionary totals and their lossless factorial
normalization. The computed Mobius and every divisor/primitive read remain. -/
namespace ReducibleFlow.Formal

def logCiSourceRowCoefficient (primitive : List GgfWordTable) (n : Nat) : Int :=
  IntPrefixSum n (fun index => if n % (index + 1) = 0 then
    logCiSourceFactor n (index + 1) * ciSourceRowTotal (primitive.getD (n / (index + 1)) []) else 0)

def rationalMobiusDivisorTrace (content : RationalSeries) (n : Nat) : Rat :=
  ((List.finRange n).map (fun index => if n % (index.val + 1) = 0 then
    mkRat (mobiusSource (index.val + 1)) (index.val + 1) * content (n / (index.val + 1)) else 0)).sum

theorem log_ci_source_entire_row_total (primitive : List GgfWordTable) (n : Nat) :
    ciSourceRowTotal (logCiSourceLevel primitive n) = logCiSourceRowCoefficient primitive n := by
  unfold logCiSourceLevel
  rw [ci_source_accumulate_whole_row_total]
  change 0 + _ = _
  rw [Int.zero_add]
  unfold ciSourceRowTotal logCiSourceSteps logCiSourceRowCoefficient IntPrefixSum
  rw [flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  dsimp only
  by_cases divides : n % (index.val + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides]
    by_cases zero : logCiSourceFactor n (index.val + 1) = 0
    · rw [ite_eq_left zero, zero, Int.zero_mul]
      rfl
    · rw [ite_eq_right zero]
      simp only [List.map_map, Function.comp_def, logCiSourceEntry]
      exact sum_map_mul_left_integer _ _ _
  · rw [ite_eq_right divides, ite_eq_right divides]
    rfl

theorem log_ci_source_normalized_factor (n : Nat) (index : Fin n)
    (divides : n % (index.val + 1) = 0) (value : Int) :
    mkRat (logCiSourceFactor n (index.val + 1) * value) (Factorial n) =
      mkRat (mobiusSource (index.val + 1)) (index.val + 1) * mkRat value (Factorial (n / (index.val + 1))) := by
  have bounds := log_ci_source_divisor_read_bounds n index divides
  have product : (index.val + 1) * (n / (index.val + 1)) = n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero divides)
  have full := native_factorial_dilation_full_scale (index.val + 1) (n / (index.val + 1)) bounds.1 bounds.2.2.1
  rw [product] at full
  have integer := congrArg (fun x : Nat => (x : Int)) full
  simp only [Int.natCast_mul] at integer
  rw [log_ci_source_factor_exact n index divides, Rat.mkRat_mul_mkRat]
  apply (Rat.mkRat_eq_iff (factorial_nonzero n)
    (Nat.mul_ne_zero (by omega) (factorial_nonzero (n / (index.val + 1))))).mpr
  simp only [Int.natCast_mul]
  calc
    _ = (mobiusSource (index.val + 1) * value) *
        ((nativeFactorialDilationFactor n (index.val + 1) : Int) *
          ((Factorial (n / (index.val + 1)) : Int) * (index.val + 1 : Nat))) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    _ = _ := by rw [integer]

theorem log_ci_source_normalized_entire_row (primitive : List GgfWordTable) (n : Nat) :
    mkRat (logCiSourceRowCoefficient primitive n) (Factorial n) =
      rationalMobiusDivisorTrace (ciSourceOrdinaryCoefficient primitive) n := by
  unfold logCiSourceRowCoefficient IntPrefixSum rationalMobiusDivisorTrace
  rw [sum_mk_rat_common_den _ _ _ (factorial_nonzero n)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  dsimp only
  by_cases divides : n % (index.val + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides]
    exact log_ci_source_normalized_factor n index divides _
  · rw [ite_eq_right divides, ite_eq_right divides, Rat.zero_mkRat]

theorem rational_mobius_divisor_trace_prefix (n : Nat) (first second : RationalSeries)
    (same : RationalSeriesAgreeThrough n first second) :
    rationalMobiusDivisorTrace first n = rationalMobiusDivisorTrace second n := by
  unfold rationalMobiusDivisorTrace
  apply congrArg List.sum
  apply List.map_congr_left
  intro index _
  by_cases divides : n % (index.val + 1) = 0
  · rw [ite_eq_left divides, ite_eq_left divides, same (n / (index.val + 1)) (Nat.div_le_self _ _)]
  · rw [ite_eq_right divides, ite_eq_right divides]

theorem log_ci_native_whole_ordinary_trace (input : List GgfWordTable) (row : Nat)
    (bounded : row < (logCiSource input).length) :
    ciSourceOrdinaryCoefficient (logCiSource input) row =
      rationalMobiusDivisorTrace (rationalSeriesLog (ciSourceOrdinaryCoefficient input)) row := by
  cases row with
  | zero =>
    unfold ciSourceOrdinaryCoefficient
    rw [log_ci_source_zero_row]
    rfl
  | succ row =>
    unfold ciSourceOrdinaryCoefficient
    rw [log_ci_source_positive_row input row bounded, log_ci_source_entire_row_total,
      log_ci_source_normalized_entire_row]
    apply rational_mobius_divisor_trace_prefix
    intro earlier within
    exact primitive_log_native_whole_ordinary_log input earlier (by
      rw [log_ci_source_length] at bounded
      rw [primitive_log_source_length]
      omega)

theorem python_digraph_log_whole_ordinary_trace (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    ciSourceOrdinaryCoefficient (pythonDigraphLogSource loops bound) row =
      rationalMobiusDivisorTrace (rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops))) row := by
  have native := log_ci_native_whole_ordinary_trace (pythonDigraphInverseSource loops bound) row (by
    change row < (pythonDigraphLogSource loops bound).length
    rw [python_digraph_log_source_length]
    omega)
  refine native.trans (rational_mobius_divisor_trace_prefix row _ _ ?_)
  intro earlier within
  apply rational_log_prefix
  intro index valid
  exact (ci_source_unlabeled_ogf_getter _ index (by rw [python_digraph_inverse_source_length]; omega)).symm.trans
    (python_digraph_inverse_ordinary_trace_getter loops bound index (by omega))

end ReducibleFlow.Formal


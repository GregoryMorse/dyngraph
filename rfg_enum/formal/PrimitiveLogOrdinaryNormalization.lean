module
public import OrdinaryLogRecurrence

@[expose] public section

/-! Exact factorial conversion of the ACTUAL _prim_log row recurrence to
the written scalar _ser_log recurrence, with the whole proper sum reversed. -/
namespace ReducibleFlow.Formal

theorem mk_rat_factorial_successor_split (value : Int) (n : Nat) :
    mkRat value (Factorial (n + 1)) = mkRat 1 (n + 1) * mkRat value (Factorial n) := by
  rw [Rat.mkRat_mul_mkRat, Int.one_mul]
  rfl

theorem mk_rat_factorial_derivative_scale (value : Int) (n : Nat) :
    mkRat value (Factorial n) = (n + 1 : Nat) * mkRat value (Factorial (n + 1)) :=
  congrFun (normalized_series_derivative (fun _ => value)) n

theorem primitive_log_normalized_binomial_term (n i : Nat) (bounded : i ≤ n) (old added : Int) :
    mkRat (old * (Binomial n i : Int) * added) (Factorial (n + 1)) =
      mkRat 1 (n + 1) * ((n + 1 - i : Nat) * mkRat old (Factorial (n + 1 - i)) * mkRat added (Factorial i)) := by
  have reordered : old * (Binomial n i : Int) * added = (Binomial n i : Int) * added * old := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  rw [reordered, mk_rat_factorial_successor_split, normalized_binomial_product n i bounded,
    mk_rat_factorial_derivative_scale old (n - i), show n + 1 - i = n - i + 1 from by omega]
  rw [Rat.mul_comm (mkRat added (Factorial i)) ((n - i + 1 : Nat) * mkRat old (Factorial (n - i + 1)))]

theorem primitive_log_source_normalized_whole_row_recurrence (input previous : List GgfWordTable) (n : Nat) :
    mkRat (primitiveLogSourceRowCoefficient input previous (n + 1)) (Factorial (n + 1)) =
      ciSourceOrdinaryCoefficient input (n + 1) - mkRat 1 (n + 1) *
        ((List.finRange n).map (fun i => (i.val + 1 : Nat) * ciSourceOrdinaryCoefficient previous (i.val + 1) *
          ciSourceOrdinaryCoefficient input (n - i.val))).sum := by
  unfold primitiveLogSourceRowCoefficient
  rw [show n + 1 - 1 = n from by omega]
  have subtraction := congrFun (normalized_series_subtract
    (fun _ => ciSourceRowTotal (input.getD (n + 1) []))
    (fun _ => IntPrefixSum n (fun index => ciSourceRowTotal (previous.getD (n + 1 - (index + 1)) []) *
      (Binomial n (index + 1) : Int) * ciSourceRowTotal (input.getD (index + 1) [])))) (n + 1)
  change mkRat _ _ = mkRat _ _ - mkRat _ _ at subtraction
  rw [subtraction]
  apply congrArg (fun total : Rat => ciSourceOrdinaryCoefficient input (n + 1) - total)
  unfold IntPrefixSum
  rw [sum_mk_rat_common_den _ _ _ (factorial_nonzero (n + 1))]
  have terms : ∀ i : Fin n,
      mkRat (ciSourceRowTotal (previous.getD (n + 1 - (i.val + 1)) []) * (Binomial n (i.val + 1) : Int) *
        ciSourceRowTotal (input.getD (i.val + 1) [])) (Factorial (n + 1)) =
      mkRat 1 (n + 1) * ((n - i.val : Nat) * ciSourceOrdinaryCoefficient previous (n - i.val) *
        ciSourceOrdinaryCoefficient input (n + 1 - (n - i.val))) := by
    intro i
    rw [primitive_log_normalized_binomial_term n (i.val + 1) (by omega)]
    unfold ciSourceOrdinaryCoefficient
    rw [show n + 1 - (i.val + 1) = n - i.val from by omega,
      show n + 1 - (n - i.val) = i.val + 1 from by omega]
  rw [congrArg List.sum (List.map_congr_left (fun i _ => terms i)), rational_sum_scale_left]
  change mkRat 1 (n + 1) * ((List.finRange n).map (fun i =>
    (fun k : Nat => (k : Rat) * ciSourceOrdinaryCoefficient previous k * ciSourceOrdinaryCoefficient input (n + 1 - k)) (n - i.val))).sum = _
  rw [rational_proper_sum_reverse n (fun k : Nat =>
    (k : Rat) * ciSourceOrdinaryCoefficient previous k * ciSourceOrdinaryCoefficient input (n + 1 - k))]
  apply congrArg (fun total : Rat => mkRat 1 (n + 1) * total)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [show n + 1 - (i.val + 1) = n - i.val from by omega]

theorem primitive_log_native_normalized_recurrence (input : List GgfWordTable) (n : Nat)
    (bounded : n + 1 < (primitiveLogSource input).length) :
    ciSourceOrdinaryCoefficient (primitiveLogSource input) (n + 1) =
      ciSourceOrdinaryCoefficient input (n + 1) - mkRat 1 (n + 1) *
        ((List.finRange n).map (fun i => (i.val + 1 : Nat) * ciSourceOrdinaryCoefficient (primitiveLogSource input) (i.val + 1) *
          ciSourceOrdinaryCoefficient input (n - i.val))).sum := by
  unfold ciSourceOrdinaryCoefficient
  rw [primitive_log_source_native_whole_row_recurrence input n bounded]
  exact primitive_log_source_normalized_whole_row_recurrence input (primitiveLogSource input) n

theorem primitive_log_native_normalized_zero (input : List GgfWordTable) :
    ciSourceOrdinaryCoefficient (primitiveLogSource input) 0 = 0 := by
  unfold ciSourceOrdinaryCoefficient
  rw [primitive_log_source_native_whole_row_zero]
  rfl

theorem primitive_log_native_whole_ordinary_log (input : List GgfWordTable) (row : Nat)
    (bounded : row < (primitiveLogSource input).length) :
    ciSourceOrdinaryCoefficient (primitiveLogSource input) row = rationalSeriesLog (ciSourceOrdinaryCoefficient input) row := by
  induction row using Nat.strongRecOn with
  | ind row ih =>
    cases row with
    | zero => exact (primitive_log_native_normalized_zero input).trans (rational_log_zero _).symm
    | succ row =>
      rw [primitive_log_native_normalized_recurrence input row bounded, rationalSeriesLog]
      apply congrArg (fun total : Rat => ciSourceOrdinaryCoefficient input (row + 1) - mkRat 1 (row + 1) * total)
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (i.val + 1) (by omega) (by omega)]

end ReducibleFlow.Formal


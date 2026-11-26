module
public import RationalDivisorReindexing

@[expose] public section

/-! Reciprocal divisor inversion with the ACTUAL computed Mobius sum and
the complete existing product/divisor reindexing. No inverse is assumed. -/
namespace ReducibleFlow.Formal

theorem rat_prefix_sum_scale_right (n : Nat) (factor : Rat) (term : Nat → Rat) :
    RatPrefixSum n (fun i => term i * factor) = RatPrefixSum n term * factor := by
  unfold RatPrefixSum
  have left := rational_sum_scale_left (List.finRange n) (fun i => term i.val) factor
  simpa only [Rat.mul_comm] using left

theorem rational_computed_mobius_divisor_sum (n : Nat) (positive : 0 < n) :
    RatPrefixSum n (fun i => if i + 1 ∣ n then (mobiusSource (i + 1) : Rat) else 0) =
      if n = 1 then 1 else 0 := by
  have counted := congrArg (fun x : Int => mkRat x 1) (mobius_actual_complete_divisor_cancellation n positive)
  unfold IntPrefixSum at counted
  rw [sum_mk_rat_common_den _ _ 1 (by omega)] at counted
  have terms : ∀ i : Fin n,
      mkRat (if i.val + 1 ∣ n then mobiusSource (i.val + 1) else 0) 1 =
        if i.val + 1 ∣ n then (mobiusSource (i.val + 1) : Rat) else 0 := by
    intro i
    by_cases divides : i.val + 1 ∣ n
    · rw [ite_eq_left divides, ite_eq_left divides, mk_rat_integer]
    · rw [ite_eq_right divides, ite_eq_right divides]
      rfl
  rw [congrArg List.sum (List.map_congr_left (fun i _ => terms i))] at counted
  by_cases unit : n = 1
  · rw [ite_eq_left unit] at counted ⊢
    exact counted
  · rw [ite_eq_right unit] at counted ⊢
    exact counted

theorem rational_reciprocal_mobius_factor (d e : Nat) :
    mkRat 1 d * mkRat (mobiusSource e) e = mkRat (mobiusSource e) (d * e) := by
  rw [Rat.mkRat_mul_mkRat, Int.one_mul]

theorem rational_divisor_double_log_row (n : Nat) (content : RationalSeries) :
    rationalEulerLogTrace (rationalMobiusDivisorTrace content) n =
      RatPrefixSum n (fun first => RatPrefixSum (n / (first + 1)) (fun second =>
        if (first + 1) * (second + 1) ∣ n then
          mkRat (mobiusSource (second + 1)) ((first + 1) * (second + 1)) * content (n / ((first + 1) * (second + 1))) else 0)) := by
  classical
  unfold rationalEulerLogTrace rationalDivisorTrace
  change RatPrefixSum n (fun first => if n % (first + 1) = 0 then
    mkRat 1 (first + 1) * rationalMobiusDivisorTrace content (n / (first + 1)) else 0) = _
  apply rat_prefix_sum_congr
  intro first _
  by_cases divides : first + 1 ∣ n
  · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd divides)]
    unfold rationalMobiusDivisorTrace
    rw [← rational_sum_scale_left]
    change RatPrefixSum (n / (first + 1)) (fun second => mkRat 1 (first + 1) *
      (if n / (first + 1) % (second + 1) = 0 then mkRat (mobiusSource (second + 1)) (second + 1) *
        content (n / (first + 1) / (second + 1)) else 0)) = _
    apply rat_prefix_sum_congr
    intro second _
    by_cases child : second + 1 ∣ n / (first + 1)
    · rw [ite_eq_left (Nat.mod_eq_zero_of_dvd child), ite_eq_left (Nat.mul_dvd_of_dvd_div divides child),
        ← Rat.mul_assoc, rational_reciprocal_mobius_factor, Nat.div_div_eq_div_mul]
    · have absent : ¬(first + 1) * (second + 1) ∣ n := fun combined => child (Nat.dvd_div_of_mul_dvd combined)
      rw [ite_eq_right (fun hit => child (Nat.dvd_of_mod_eq_zero hit)), ite_eq_right absent, Rat.mul_zero]
  · rw [ite_eq_right (fun hit => divides (Nat.dvd_of_mod_eq_zero hit))]
    have terms : ∀ second, second < n / (first + 1) →
        (if (first + 1) * (second + 1) ∣ n then mkRat (mobiusSource (second + 1)) ((first + 1) * (second + 1)) *
          content (n / ((first + 1) * (second + 1))) else 0) = (0 : Rat) := by
      intro second _
      exact ite_eq_right (fun combined => divides (Nat.dvd_trans (Nat.dvd_mul_right _ _) combined))
    exact ((rat_prefix_sum_congr _ _ _ terms).trans (sum_map_zero_rational _)).symm

theorem mk_rat_numerator_scale (value : Int) (denominator : Nat) :
    mkRat value denominator = (value : Rat) * mkRat 1 denominator := by
  rw [← mk_rat_integer value, Rat.mkRat_mul_mkRat, Int.mul_one, Nat.one_mul]

theorem rational_euler_mobius_complete_inverse (content : RationalSeries) (zero : content 0 = 0) :
    rationalEulerLogTrace (rationalMobiusDivisorTrace content) = content := by
  classical
  funext n
  cases n with
  | zero => exact zero.symm
  | succ n =>
    rw [rational_divisor_double_log_row,
      positive_product_pair_whole_rational_exchange (n + 1) (fun d e =>
        if d * e ∣ n + 1 then mkRat (mobiusSource e) (d * e) * content ((n + 1) / (d * e)) else 0)]
    have reordered := rat_prefix_sum_congr (n + 1) _ _ (fun first _ =>
      rat_prefix_sum_congr ((n + 1) / (first + 1)) _ _ (fun second _ =>
        congrArg (fun product => if product ∣ n + 1 then mkRat (mobiusSource (first + 1)) product *
          content ((n + 1) / product) else 0) (Nat.mul_comm (second + 1) (first + 1))))
    rw [reordered, positive_product_divisor_whole_rational_reindex (n + 1) (fun d e =>
      if d * e ∣ n + 1 then mkRat (mobiusSource d) (d * e) * content ((n + 1) / (d * e)) else 0)]
    have rows : ∀ product, product < n + 1 →
        RatPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
          (if (divisor + 1) * ((product + 1) / (divisor + 1)) ∣ n + 1 then
            mkRat (mobiusSource (divisor + 1)) ((divisor + 1) * ((product + 1) / (divisor + 1))) *
              content ((n + 1) / ((divisor + 1) * ((product + 1) / (divisor + 1)))) else 0) else 0) =
        if product = 0 then content (n + 1) else 0 := by
      intro product _
      have changed : RatPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
          (if (divisor + 1) * ((product + 1) / (divisor + 1)) ∣ n + 1 then
            mkRat (mobiusSource (divisor + 1)) ((divisor + 1) * ((product + 1) / (divisor + 1))) *
              content ((n + 1) / ((divisor + 1) * ((product + 1) / (divisor + 1)))) else 0) else 0) =
        RatPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
          (if product + 1 ∣ n + 1 then mkRat (mobiusSource (divisor + 1)) (product + 1) *
            content ((n + 1) / (product + 1)) else 0) else 0) := by
        apply rat_prefix_sum_congr
        intro divisor _
        by_cases divides : divisor + 1 ∣ product + 1
        · rw [ite_eq_left divides, ite_eq_left divides, Nat.mul_div_cancel' divides]
        · rw [ite_eq_right divides, ite_eq_right divides]
      rw [changed]
      by_cases parent : product + 1 ∣ n + 1
      · have factor : RatPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
            (if product + 1 ∣ n + 1 then mkRat (mobiusSource (divisor + 1)) (product + 1) *
              content ((n + 1) / (product + 1)) else 0) else 0) =
          RatPrefixSum (product + 1) (fun divisor => (if divisor + 1 ∣ product + 1 then
            (mobiusSource (divisor + 1) : Rat) else 0) * (mkRat 1 (product + 1) * content ((n + 1) / (product + 1)))) := by
          apply rat_prefix_sum_congr
          intro divisor _
          by_cases divides : divisor + 1 ∣ product + 1
          · rw [ite_eq_left divides, ite_eq_left divides, ite_eq_left parent, mk_rat_numerator_scale, Rat.mul_assoc]
          · rw [ite_eq_right divides, ite_eq_right divides, Rat.zero_mul]
        rw [factor, rat_prefix_sum_scale_right, rational_computed_mobius_divisor_sum (product + 1) (by omega)]
        by_cases unit : product = 0
        · subst product
          rw [ite_eq_left rfl, ite_eq_left rfl, Rat.one_mul, Nat.div_one]
          change mkRat 1 1 * content (n + 1) = content (n + 1)
          rw [mk_rat_integer, Rat.intCast_one, Rat.one_mul]
        · rw [ite_eq_right (by omega), ite_eq_right unit, Rat.zero_mul]
      · have allZero : RatPrefixSum (product + 1) (fun divisor => if divisor + 1 ∣ product + 1 then
            (if product + 1 ∣ n + 1 then mkRat (mobiusSource (divisor + 1)) (product + 1) *
              content ((n + 1) / (product + 1)) else 0) else 0) = RatPrefixSum (product + 1) (fun _ => 0) := by
          apply rat_prefix_sum_congr
          intro divisor _
          by_cases divides : divisor + 1 ∣ product + 1
          · rw [ite_eq_left divides, ite_eq_right parent]
          · rw [ite_eq_right divides]
        rw [allZero]
        have absent : product ≠ 0 := by intro hit; rw [hit] at parent; exact parent (Nat.one_dvd _)
        rw [ite_eq_right absent]
        exact sum_map_zero_rational _
    rw [rat_prefix_sum_congr (n + 1) _ _ rows]
    unfold RatPrefixSum
    rw [← rational_range_fin_sum (n + 1) (fun index => if index = 0 then content (n + 1) else 0)]
    simpa only [eq_comm] using rational_range_single (n + 1) 0 (Nat.zero_lt_succ _) (content (n + 1))

end ReducibleFlow.Formal


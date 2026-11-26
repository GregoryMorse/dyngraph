module
public import FactorialDilationQuotients

@[expose] public section

/-! Exact actual class-weight normalization and source signed row factor
for the entire unpointed Strong single-orbit graph cell. -/
namespace ReducibleFlow.Formal

universe u w

theorem arithmetic_class_weight_full_scale (profile : NumericCycleProfile) :
    arithmeticCycleClassWeight profile * numericCycleCentralizerFactor profile =
      Factorial (numericCycleProfileWeight profile) :=
  Nat.div_mul_cancel (arithmetic_cycle_class_weight_divisibility profile)

theorem strong_single_orbit_class_weight_dilation (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    arithmeticCycleClassWeight profile * (length + 1) ^ (numericCycleProfileCycleCount profile - 1) =
      nativeFactorialDilationFactor (numericCycleProfileWeight profile) (length + 1) *
        arithmeticCycleClassWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) := by
  let q := numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)
  let d := length + 1
  let m := numericCycleProfileWeight q
  let n := numericCycleProfileWeight profile
  let k := numericCycleProfileCycleCount profile
  have weight : n = d * m := numeric_profile_quotient_weight_dilation profile length nonempty divisible
  have mPositive : 0 < m := numeric_profile_quotient_weight_positive profile length nonempty divisible
  have dPositive : 0 < d := Nat.zero_lt_succ length
  have original := arithmetic_class_weight_full_scale profile
  rw [numeric_centralizer_quotient_dilation profile length nonempty divisible] at original
  have quotient := arithmetic_class_weight_full_scale q
  have scaled : nativeFactorialDilationFactor n d * (Factorial m * d) = Factorial n := by
    rw [weight]
    exact native_factorial_dilation_full_scale d m dPositive mPositive
  have full : (arithmeticCycleClassWeight profile * d ^ k) * numericCycleCentralizerFactor q =
      (nativeFactorialDilationFactor n d * d * arithmeticCycleClassWeight q) * numericCycleCentralizerFactor q := by
    calc
      _ = Factorial n := by simpa only [Nat.mul_assoc] using original
      _ = nativeFactorialDilationFactor n d * (Factorial m * d) := scaled.symm
      _ = _ := by rw [← quotient]; simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have balanced := Nat.eq_of_mul_eq_mul_right (numeric_cycle_centralizer_factor_positive q) full
  have positiveK : 0 < k := Nat.pos_of_ne_zero nonempty
  have power : d ^ k = d ^ (k - 1) * d := by
    conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ]
  apply Nat.eq_of_mul_eq_mul_right dPositive
  calc
    (arithmeticCycleClassWeight profile * d ^ (k - 1)) * d = arithmeticCycleClassWeight profile * d ^ k := by
      rw [power, Nat.mul_assoc]
    _ = nativeFactorialDilationFactor n d * d * arithmeticCycleClassWeight q := balanced
    _ = (nativeFactorialDilationFactor n d * arithmeticCycleClassWeight q) * d := by
      simp only [Nat.mul_left_comm, Nat.mul_comm]

theorem strong_single_orbit_class_count_dilation (loops : Bool) (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    arithmeticCycleClassWeight profile * numericStrongSingleOrbitContent loops profile length =
      nativeFactorialDilationFactor (numericCycleProfileWeight profile) (length + 1) *
        (arithmeticCycleClassWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) *
          actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))) := by
  rw [numeric_strong_single_orbit_no_header_guard loops profile length nonempty divisible, ← Nat.mul_assoc,
    strong_single_orbit_class_weight_dilation profile length nonempty divisible, Nat.mul_assoc]

theorem strong_profile_signed_source_dilation_exact (coefficient : Int) (profile : NumericCycleProfile) (length : Nat)
    (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    nativeSignedFactorialDilationFactor coefficient (numericCycleProfileWeight profile) (length + 1) =
      coefficient * (nativeFactorialDilationFactor (numericCycleProfileWeight profile) (length + 1) : Int) := by
  have weight := numeric_profile_quotient_weight_dilation profile length nonempty divisible
  rw [weight]
  exact native_signed_factorial_dilation_exact coefficient (length + 1)
    (numericCycleProfileWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)))
    (Nat.zero_lt_succ length) (numeric_profile_quotient_weight_positive profile length nonempty divisible)

theorem strong_single_orbit_signed_class_source_term (coefficient : Int) (loops : Bool) (profile : NumericCycleProfile)
    (length : Nat) (nonempty : numericCycleProfileCycleCount profile ≠ 0)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) :
    nativeSignedFactorialDilationFactor coefficient (numericCycleProfileWeight profile) (length + 1) *
      (arithmeticCycleClassWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) *
        actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) : Nat) =
      coefficient * (arithmeticCycleClassWeight profile * numericStrongSingleOrbitContent loops profile length : Nat) := by
  rw [strong_profile_signed_source_dilation_exact coefficient profile length nonempty divisible,
    strong_single_orbit_class_count_dilation loops profile length nonempty divisible]
  simp only [Int.natCast_mul, Int.mul_assoc]


theorem strong_single_orbit_literal_graph_class_dilation {V : Type u} {I : Type w}
    (vertices : FiniteListing V) (cycles : FiniteListing I) (permutation : LabelIso V V)
    (sizes : I → Nat) (positive : ∀ index, 0 < sizes index)
    (atlas : PermutationCycleAtlas permutation sizes positive) (profile : NumericCycleProfile)
    (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (length : Nat)
    (divisible : NumericCycleProfileDivisible profile (length + 1)) (anchor : V) (loops : Bool) :
    arithmeticCycleClassWeight profile *
      finiteCardinality ⟨exactStrongSingleOrbitGraphListing vertices permutation length anchor loops⟩ =
      nativeFactorialDilationFactor (numericCycleProfileWeight profile) (length + 1) *
        (arithmeticCycleClassWeight (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length)) *
          actualStrongProfileCount loops (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))) := by
  have nonempty : numericCycleProfileCycleCount profile ≠ 0 := by
    rw [numeric_cycle_profile_atlas_cycle_count vertices cycles permutation sizes positive atlas profile same]
    exact Nat.ne_of_gt (finite_listing_positive cycles (atlas.labels.forward anchor).fst)
  rw [numeric_strong_single_orbit_literal_graph_count vertices cycles permutation sizes positive atlas profile same length anchor loops]
  exact strong_single_orbit_class_count_dilation loops profile length nonempty divisible

end ReducibleFlow.Formal


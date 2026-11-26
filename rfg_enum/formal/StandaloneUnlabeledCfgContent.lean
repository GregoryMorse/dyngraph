module
public import StandaloneUnlabeledCfgQuotients

@[expose] public section

/-! Actual scalar _eq_content arithmetic with the genuine fixed-header
evaluator. The absent-unit branch makes no child query; its effective
quotient-minus-unit query has the original proved strict descent. -/
namespace ReducibleFlow.Formal

theorem standalone_unlabeled_ms_sub_positive (word selected : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) :
    ∀ length, length ∈ standaloneUnlabeledMsSub word selected → 0 < length := by
  intro length member
  have occupied := List.count_pos_iff.mpr member
  rw [standalone_unlabeled_ms_sub_count] at occupied
  have original : 0 < word.count length := by omega
  exact positive length (List.count_pos_iff.mp original)

def standaloneUnlabeledHeaderWordEvaluate (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : Nat :=
  numericFixedHeaderEvaluate (standaloneUnlabeledWordProfile word positive)

theorem standalone_unlabeled_header_word_native (profile : NumericCycleProfile)
    (positive : ∀ length, length ∈ unrestrictedCycleProfileWord profile → 0 < length) :
    standaloneUnlabeledHeaderWordEvaluate (unrestrictedCycleProfileWord profile) positive =
      numericFixedHeaderTable profile := by
  rw [standaloneUnlabeledHeaderWordEvaluate, numeric_fixed_header_evaluate_model]
  exact numeric_fixed_header_table_profile_invariant _ profile
    (funext (unrestricted_profile_word_multiplicity profile))

def standaloneUnlabeledContentOperator (headers : List Nat → Int)
    (period : Nat) (gamma : List Nat) : Int :=
  if gamma.count 1 = 0 then 0 else
    ((period ^ (gamma.length - 1) * gamma.count 1 : Nat) : Int) *
      headers (standaloneUnlabeledMsSub gamma [1])

def standaloneUnlabeledContentNative (period : Nat) (gamma : List Nat)
    (positive : ∀ length, length ∈ gamma → 0 < length) : Int :=
  if gamma.count 1 = 0 then 0 else
    ((period ^ (gamma.length - 1) * gamma.count 1 : Nat) : Int) *
      (standaloneUnlabeledHeaderWordEvaluate (standaloneUnlabeledMsSub gamma [1])
        (standalone_unlabeled_ms_sub_positive gamma [1] positive) : Int)

theorem standalone_unlabeled_content_operator_absent (headers : List Nat → Int)
    (period : Nat) (gamma : List Nat) (absent : gamma.count 1 = 0) :
    standaloneUnlabeledContentOperator headers period gamma = 0 := by
  rw [standaloneUnlabeledContentOperator, ite_eq_left absent]

theorem standalone_unlabeled_content_native_operator (headers : List Nat → Int)
    (period : Nat) (gamma : List Nat)
    (positive : ∀ length, length ∈ gamma → 0 < length)
    (callback : headers (standaloneUnlabeledMsSub gamma [1]) =
      (standaloneUnlabeledHeaderWordEvaluate (standaloneUnlabeledMsSub gamma [1])
        (standalone_unlabeled_ms_sub_positive gamma [1] positive) : Int)) :
    standaloneUnlabeledContentOperator headers period gamma =
      standaloneUnlabeledContentNative period gamma positive := by
  unfold standaloneUnlabeledContentOperator standaloneUnlabeledContentNative
  rw [callback]

theorem standalone_unlabeled_content_native_profile_word (profile : NumericCycleProfile)
    (period : Nat)
    (positive : ∀ length, length ∈ unrestrictedCycleProfileWord profile → 0 < length) :
    standaloneUnlabeledContentNative period (unrestrictedCycleProfileWord profile) positive =
      ((period ^ ((unrestrictedCycleProfileWord profile).length - 1) * profile.multiplicity 1 : Nat) : Int) *
        (numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) : Int) := by
  have header :
      standaloneUnlabeledHeaderWordEvaluate
        (standaloneUnlabeledMsSub (unrestrictedCycleProfileWord profile) [1])
        (standalone_unlabeled_ms_sub_positive _ [1] positive) =
      numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) := by
    rw [standaloneUnlabeledHeaderWordEvaluate, numeric_fixed_header_evaluate_model]
    apply numeric_fixed_header_table_profile_invariant
    funext length
    exact (congrArg (fun word => word.count length)
      (standalone_unlabeled_remove_unit_native_word profile)).trans
      (unrestricted_profile_word_multiplicity _ length)
  unfold standaloneUnlabeledContentNative
  rw [unrestricted_profile_word_multiplicity]
  by_cases absent : profile.multiplicity 1 = 0
  · simp only [absent, ite_true, Nat.mul_zero, Int.natCast_zero, Int.zero_mul]
  · rw [ite_eq_right absent, header]

theorem standalone_unlabeled_quotient_content_native (profile : NumericCycleProfile)
    (periodIndex : Nat) (divisible : NumericCycleProfileDivisible profile (periodIndex + 1))
    (positive : ∀ length,
      length ∈ standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord profile) →
      0 < length) :
    standaloneUnlabeledContentNative (periodIndex + 1)
      (standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord profile)) positive =
      (singleOrbitContentCell numericFixedHeaderTable profile periodIndex : Int) := by
  have moved :
      standaloneUnlabeledContentNative (periodIndex + 1)
        (standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord profile)) positive =
      standaloneUnlabeledContentNative (periodIndex + 1)
        (unrestrictedCycleProfileWord (numericCycleProfileQuotient profile (periodIndex + 1)
          (Nat.zero_lt_succ periodIndex))) (unrestricted_profile_word_positive _) := by
    have same := standalone_unlabeled_quotient_word_native profile (periodIndex + 1)
      (Nat.zero_lt_succ periodIndex) divisible
    let first : {word : List Nat // ∀ length, length ∈ word → 0 < length} :=
      ⟨_, positive⟩
    let second : {word : List Nat // ∀ length, length ∈ word → 0 < length} :=
      ⟨_, unrestricted_profile_word_positive
        (numericCycleProfileQuotient profile (periodIndex + 1) (Nat.zero_lt_succ periodIndex))⟩
    have equal : first = second := Subtype.ext same
    exact congrArg
      (fun gamma : {word : List Nat // ∀ length, length ∈ word → 0 < length} =>
        standaloneUnlabeledContentNative (periodIndex + 1) gamma.val gamma.property)
      equal
  rw [moved, standalone_unlabeled_content_native_profile_word]
  have length := standalone_unlabeled_quotient_word_length (periodIndex + 1) (unrestrictedCycleProfileWord profile)
  rw [standalone_unlabeled_quotient_word_native profile (periodIndex + 1)
    (Nat.zero_lt_succ periodIndex) divisible] at length
  have count := length.trans (standalone_unlabeled_profile_word_cycle_count profile)
  rw [count]
  change ((periodIndex + 1) ^ (numericCycleProfileCycleCount profile - 1) *
    profile.multiplicity ((periodIndex + 1) * 1) : Nat) *
      (numericFixedHeaderTable (numericCycleProfileRemoveUnit
        (numericCycleProfileQuotient profile (periodIndex + 1) (Nat.zero_lt_succ periodIndex))) : Int) = _
  rw [Nat.mul_one]
  unfold singleOrbitContentCell
  by_cases absent : profile.multiplicity (periodIndex + 1) = 0
  · simp only [absent, ite_true, Nat.mul_zero, Int.natCast_zero, Int.zero_mul]
  · simp only [absent, ite_false, divisible, ite_true, Int.natCast_mul, Int.mul_assoc]

theorem standalone_unlabeled_quotient_content_positive_word (profile : NumericCycleProfile)
    (periodIndex : Nat) (divisible : NumericCycleProfileDivisible profile (periodIndex + 1)) :
    ∀ length,
      length ∈ standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord profile) →
      0 < length := by
  rw [standalone_unlabeled_quotient_word_native profile (periodIndex + 1)
    (Nat.zero_lt_succ periodIndex) divisible]
  exact unrestricted_profile_word_positive _

theorem standalone_unlabeled_content_header_request_decreases (profile : NumericCycleProfile)
    (periodIndex : Nat) (divisible : NumericCycleProfileDivisible profile (periodIndex + 1))
    (occupied : 0 <
      (standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord profile)).count 1) :
    (standaloneUnlabeledMsSub
      (standaloneUnlabeledQuotientWord (periodIndex + 1) (unrestrictedCycleProfileWord profile)) [1]).sum <
      numericCycleProfileWeight profile := by
  have present : 0 < profile.multiplicity (periodIndex + 1) := by
    rw [standalone_unlabeled_quotient_word_unit_count profile (periodIndex + 1)
      (Nat.zero_lt_succ periodIndex) divisible] at occupied
    exact occupied
  rw [standalone_unlabeled_quotient_word_native profile (periodIndex + 1)
    (Nat.zero_lt_succ periodIndex) divisible, standalone_unlabeled_remove_unit_native_word,
    unrestricted_profile_word_weight]
  exact numeric_single_orbit_call_decreases profile periodIndex divisible present

end ReducibleFlow.Formal


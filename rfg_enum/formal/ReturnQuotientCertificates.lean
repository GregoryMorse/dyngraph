module
public import ReturnArithmeticCertificates

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace ReducibleFlow.Formal

def returnQuotientPrefixCertificate : IntegerSeries
  | 0 => 0
  | 1 => 1
  | 2 => 12
  | 3 => 213
  | 4 => 5240
  | 5 => 166585
  | 6 => 6521100
  | _ => 0

theorem return_quotient_prefix_certificate (n : Nat) (bound : n ≤ 6) :
    exponentialUnitQuotient (returnSeriesDenominator flatTauPrefixCertificate)
      (returnSeriesNumerator flatTauPrefixCertificate) n = returnQuotientPrefixCertificate n := by
  rw [exponential_unit_quotient_prefix n _ returnDenominatorPrefixCertificate _ returnNumeratorPrefixCertificate
    (fun j smaller => return_denominator_prefix_certificate j (Nat.le_trans smaller bound))
    (fun j smaller => return_numerator_prefix_certificate j (Nat.le_trans smaller bound))]
  have through : ∀ m, m ≤ 6 →
      exponentialUnitQuotient returnDenominatorPrefixCertificate returnNumeratorPrefixCertificate m =
        returnQuotientPrefixCertificate m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro bounded
      cases m with
      | zero =>
        rw [exponentialUnitQuotient]
        rfl
      | succ m =>
        rw [exponentialUnitQuotient]
        have tails := congrArg List.sum (List.map_congr_left (l := List.finRange (m + 1))
          (fun i _ => congrArg
            (fun value : Int => (Binomial (m + 1) (i.val + 1) : Int) *
              returnDenominatorPrefixCertificate (i.val + 1) * value)
            (ih (m - i.val) (by omega) (by omega))))
        rw [tails]
        have alternatives : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases alternatives with equal | equal | equal | equal | equal | equal
        all_goals
          subst m
          decide +kernel
  exact through n bound

theorem return_coefficient_small_certificate (n : Nat) (bound : n ≤ 6) :
    returnCoefficientCount n = flatExpPrefixCertificate n + returnQuotientPrefixCertificate n := by
  rw [return_coefficient_prefix_certificate n bound, flat_exp_prefix_certificate n bound,
    return_quotient_prefix_certificate n bound]

end ReducibleFlow.Formal


module
public import ReturnSeriesGraphCounts
public import ReturnQuotientCertificates

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace ReducibleFlow.Formal

set_option maxHeartbeats 1600000 in
theorem return_coefficient_prefix :
    returnCoefficientCount 0 = 1 ∧ returnCoefficientCount 1 = 2 ∧
      returnCoefficientCount 2 = 19 ∧ returnCoefficientCount 3 = 310 ∧
      returnCoefficientCount 4 = 7297 ∧ returnCoefficientCount 5 = 225666 ∧
      returnCoefficientCount 6 = 8667295 := by
  exact ⟨(return_coefficient_small_certificate 0 (by decide)).trans (by decide +kernel),
    (return_coefficient_small_certificate 1 (by decide)).trans (by decide +kernel),
    (return_coefficient_small_certificate 2 (by decide)).trans (by decide +kernel),
    (return_coefficient_small_certificate 3 (by decide)).trans (by decide +kernel),
    (return_coefficient_small_certificate 4 (by decide)).trans (by decide +kernel),
    (return_coefficient_small_certificate 5 (by decide)).trans (by decide +kernel),
    (return_coefficient_small_certificate 6 (by decide)).trans (by decide +kernel)⟩

theorem actual_return_leaf_prefix :
    ReturnLeafNumber 0 = 1 ∧ ReturnLeafNumber 1 = 2 ∧ ReturnLeafNumber 2 = 19 ∧
      ReturnLeafNumber 3 = 310 ∧ ReturnLeafNumber 4 = 7297 ∧ ReturnLeafNumber 5 = 225666 ∧
      ReturnLeafNumber 6 = 8667295 := by
  have prefixValues := return_coefficient_prefix
  exact ⟨Int.ofNat.inj ((actual_return_number_coefficient_solution 0).trans prefixValues.1),
    Int.ofNat.inj ((actual_return_number_coefficient_solution 1).trans prefixValues.2.1),
    Int.ofNat.inj ((actual_return_number_coefficient_solution 2).trans prefixValues.2.2.1),
    Int.ofNat.inj ((actual_return_number_coefficient_solution 3).trans prefixValues.2.2.2.1),
    Int.ofNat.inj ((actual_return_number_coefficient_solution 4).trans prefixValues.2.2.2.2.1),
    Int.ofNat.inj ((actual_return_number_coefficient_solution 5).trans prefixValues.2.2.2.2.2.1),
    Int.ofNat.inj ((actual_return_number_coefficient_solution 6).trans prefixValues.2.2.2.2.2.2)⟩

end ReducibleFlow.Formal


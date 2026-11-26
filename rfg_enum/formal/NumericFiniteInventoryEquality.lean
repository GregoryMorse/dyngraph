module
public import NumericMarkedVectorRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericCycleInventoryEqual (first second : NumericCycleProfile) : Bool :=
  decide (∀ length : Fin (max first.bound second.bound + 1),
    first.multiplicity length.val = second.multiplicity length.val)

theorem numeric_cycle_inventory_equal_iff (first second : NumericCycleProfile) :
    numericCycleInventoryEqual first second = true ↔ first.multiplicity = second.multiplicity := by
  simp only [numericCycleInventoryEqual, decide_eq_true_eq]
  constructor
  · intro same
    funext length
    by_cases within : length ≤ max first.bound second.bound
    · exact same ⟨length, Nat.lt_succ_of_le within⟩
    · have beyond : max first.bound second.bound < length := by omega
      have left := first.outside length (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond)
      have right := second.outside length (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond)
      exact left.trans right.symm
  · intro same length
    exact congrFun same length.val

theorem numeric_cycle_inventory_equal_sum_iff (first second output : NumericCycleProfile) :
    numericCycleInventoryEqual (numericCycleProfileSum first second) output = true ↔
      addOrbitInventories first.multiplicity second.multiplicity = output.multiplicity :=
  numeric_cycle_inventory_equal_iff (numericCycleProfileSum first second) output

theorem numeric_cycle_profile_weight_zero_inventory (profile : NumericCycleProfile) :
    numericCycleProfileWeight profile = 0 ↔ profile.multiplicity = emptyEquivariantInventory := by
  constructor
  · intro zero
    exact (numeric_cycle_profile_permutation_inventory profile).symm.trans
      (permutation_orbit_inventory_empty (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile)
        (numeric_cycle_profile_zero_weight_empty profile zero))
  · intro empty
    exact (numeric_cycle_profile_weight_invariant profile emptyNumericCycleProfile empty).trans empty_numeric_cycle_profile_weight

end ReducibleFlow.Formal


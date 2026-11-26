module
public import NumericQuotientCycleProfiles

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

theorem cycle_length_inventory_selected_count (cycles : FiniteListing I) (sizes : I → Nat) (length : Nat) :
    (subtypeListing cycles (fun index => sizes index = length)).elements.length =
      CycleIndexLengthInventory cycles sizes length := by
  classical
  have indicator := sum_map_indicator_filter cycles.elements sizes length 1
  rw [Nat.mul_one] at indicator
  exact (subtypeListing_length cycles (fun index => sizes index = length)).trans indicator.symm

theorem cycle_length_inventory_positive_iff (cycles : FiniteListing I) (sizes : I → Nat) (length : Nat) :
    0 < CycleIndexLengthInventory cycles sizes length ↔ ∃ index, sizes index = length := by
  classical
  constructor
  · intro positive
    by_cases represented : ∃ index, sizes index = length
    · exact represented
    · have empty := finite_listing_empty (subtypeListing cycles (fun index => sizes index = length))
        (fun index => represented ⟨index.val, index.property⟩)
      have zero := congrArg List.length empty
      rw [cycle_length_inventory_selected_count cycles sizes length] at zero
      change CycleIndexLengthInventory cycles sizes length = 0 at zero
      omega
  · rintro ⟨index, same⟩
    rw [← cycle_length_inventory_selected_count cycles sizes length]
    exact finite_listing_positive (subtypeListing cycles (fun index => sizes index = length)) ⟨index, same⟩

def NumericCycleProfileDivisible (profile : NumericCycleProfile) (period : Nat) : Prop :=
  ∀ length : Fin (profile.bound + 1), 0 < profile.multiplicity length.val → period ∣ length.val

theorem numeric_cycle_profile_divisible_model (cycles : FiniteListing I) (sizes : I → Nat)
    (profile : NumericCycleProfile) (same : CycleIndexLengthInventory cycles sizes = profile.multiplicity) (period : Nat) :
    NumericCycleProfileDivisible profile period ↔ ∀ index, period ∣ sizes index := by
  constructor
  · intro divisible index
    have positive : 0 < profile.multiplicity (sizes index) := by
      rw [← congrFun same (sizes index)]
      exact (cycle_length_inventory_positive_iff cycles sizes (sizes index)).mpr ⟨index, rfl⟩
    have within : sizes index < profile.bound + 1 := by
      by_cases outside : profile.bound < sizes index
      · have zero := profile.outside (sizes index) outside
        omega
      · omega
    exact divisible ⟨sizes index, within⟩ positive
  · intro divisible length occupied
    have positive : 0 < CycleIndexLengthInventory cycles sizes length.val := by
      rw [congrFun same length.val]
      exact occupied
    obtain ⟨index, matching⟩ := (cycle_length_inventory_positive_iff cycles sizes length.val).mp positive
    exact matching ▸ divisible index

end ReducibleFlow.Formal



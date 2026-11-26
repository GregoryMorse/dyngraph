module
public import EndpointClassBinomialNormalization
public import LogCiStrongProfileInvariance
public import NumericPointedRegionCounts
public import NumericUnitPoolProfile

@[expose] public section

/-! Exact fixed-root/class-coefficient conversion. Selecting ONE unit
cycle in the complete class normalization gives m₁*C(p)=|p|*C(p−1).
No fixed-root count or executable coefficient is assumed. -/
namespace ReducibleFlow.Formal

def fixedRootUnitSelection (profile : NumericCycleProfile) (present : 0 < profile.multiplicity 1) :
    NumericCycleSelectionVector profile := fun length =>
  if unit : length.val = 1 then ⟨1, by rw [unit]; omega⟩ else ⟨0, Nat.zero_lt_succ _⟩

theorem fixed_root_unit_selection_inventory (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    (numericCycleSelectedProfile profile (fixedRootUnitSelection profile present)).multiplicity =
      unitPoolNumericProfile.multiplicity := by
  funext length
  by_cases within : length ≤ profile.bound
  · let index : Fin (profile.bound + 1) := ⟨length, by omega⟩
    rw [numeric_selected_profile_multiplicity_at profile (fixedRootUnitSelection profile present) index]
    change (fixedRootUnitSelection profile present index).val = singletonOrbitInventory 1 length
    by_cases unit : length = 1
    · simp [fixedRootUnitSelection, index, unit, singletonOrbitInventory]
    · simp [fixedRootUnitSelection, index, unit, singletonOrbitInventory, Ne.symm unit]
  · have above : profile.bound < length := by omega
    have notUnit : length ≠ 1 := by
      intro same
      rw [same] at above
      have none := profile.outside 1 above
      omega
    rw [(numericCycleSelectedProfile profile (fixedRootUnitSelection profile present)).outside length above]
    simp [unitPoolNumericProfile, singletonOrbitInventory, Ne.symm notUnit]

theorem fixed_root_unit_selection_remainder (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    (numericCycleRemainderProfile profile (fixedRootUnitSelection profile present)).multiplicity =
      (numericCycleProfileRemoveUnit profile).multiplicity := by
  have selected := fixed_root_unit_selection_inventory profile present
  funext length
  have value := congrFun selected length
  change numericCycleSelectionMultiplicity profile (fixedRootUnitSelection profile present) length =
    singletonOrbitInventory 1 length at value
  change profile.multiplicity length - numericCycleSelectionMultiplicity profile (fixedRootUnitSelection profile present) length =
    removeOrbitInventory profile.multiplicity 1 length
  rw [value]
  by_cases unit : length = 1
  · simp [unit, singletonOrbitInventory, removeOrbitInventory]
  · simp [singletonOrbitInventory, removeOrbitInventory, Ne.symm unit]

theorem fixed_root_unit_selection_binomial (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    numericCycleSelectionBinomial profile (fixedRootUnitSelection profile present) = (profile.multiplicity 1 : Int) := by
  have within : 1 ≤ profile.bound := by
    by_cases bounded : 1 ≤ profile.bound
    · exact bounded
    · have none := profile.outside 1 (by omega)
      omega
  let unit : Fin (profile.bound + 1) := ⟨1, by omega⟩
  unfold numericCycleSelectionBinomial
  rw [product_map_nat_cast]
  apply congrArg (fun n : Nat => (n : Int))
  have terms : (fun length : Fin (profile.bound + 1) =>
      Binomial (profile.multiplicity length.val) (fixedRootUnitSelection profile present length).val) =
      (fun length => if length = unit then profile.multiplicity 1 else 1) := by
    funext length
    by_cases same : length = unit
    · subst length
      simp [fixedRootUnitSelection, unit, binomial_one_column]
    · have notUnit : length.val ≠ 1 := fun equal => same (Fin.ext equal)
      simp [fixedRootUnitSelection, notUnit, same, binomial_zero_column]
  rw [terms]
  exact product_map_single (finListing (profile.bound + 1)).nodup unit
    ((finListing (profile.bound + 1)).complete unit) _

theorem fixed_root_singleton_profile_weight : numericCycleProfileWeight unitPoolNumericProfile = 1 := rfl

theorem fixed_root_singleton_profile_class : arithmeticCycleClassWeight unitPoolNumericProfile = 1 := rfl

theorem fixed_root_whole_class_normalization_integer (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    (arithmeticCycleClassWeight profile : Int) * (profile.multiplicity 1 : Int) =
      (numericCycleProfileWeight profile : Int) * (arithmeticCycleClassWeight (numericCycleProfileRemoveUnit profile) : Int) := by
  have selected := fixed_root_unit_selection_inventory profile present
  have remainder := fixed_root_unit_selection_remainder profile present
  have counted := endpoint_cycle_class_binomial_normalization profile (fixedRootUnitSelection profile present)
  rw [fixed_root_unit_selection_binomial,
    numeric_cycle_profile_weight_invariant _ _ selected,
    log_ci_class_weight_inventory_invariant _ _ selected,
    log_ci_class_weight_inventory_invariant _ _ remainder,
    fixed_root_singleton_profile_weight, fixed_root_singleton_profile_class,
    binomial_one_column, Nat.one_mul, Int.natCast_mul] at counted
  exact counted

theorem fixed_root_whole_class_normalization (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    arithmeticCycleClassWeight profile * profile.multiplicity 1 =
      numericCycleProfileWeight profile * arithmeticCycleClassWeight (numericCycleProfileRemoveUnit profile) := by
  have counted := fixed_root_whole_class_normalization_integer profile present
  rw [← Int.natCast_mul, ← Int.natCast_mul] at counted
  exact Int.ofNat_inj.mp counted

end ReducibleFlow.Formal


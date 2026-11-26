module
public import NumericCoReachSinkNative

@[expose] public section

/-! Complete E/G2 native output tables and their exact supported sum.
Unsupported arithmetic inventories contribute proved zeros. -/
namespace ReducibleFlow.Formal

def numericCoReachSinkNativeTable (pools profile : NumericCycleProfile) : List (NumericCycleProfile × Nat) :=
  (arithmeticNumericInventoryProfiles (numericCycleProfileWeight profile)).map
    (fun output => (output, numericCoReachSinkEvaluate pools profile output))

theorem numeric_coreach_sink_complete_native_table (pools profile : NumericCycleProfile) :
    numericCoReachSinkNativeTable pools profile =
      (arithmeticNumericInventoryProfiles (numericCycleProfileWeight profile)).map
        (fun output => (output, numericEquivariantCoReachSinkTable pools profile output.multiplicity)) := by
  apply List.map_congr_left
  intro output _
  rw [numeric_coreach_sink_evaluate_model]

def numericCoReachSinkNativeSum (pools profile : NumericCycleProfile) : Nat :=
  ((arithmeticNumericInventoryProfiles (numericCycleProfileWeight profile)).map
    (numericCoReachSinkEvaluate pools profile)).sum

theorem numeric_coreach_sink_native_sum_model (pools profile : NumericCycleProfile) :
    (numericCoReachSinkNativeSum pools profile : Int) =
      numericInventorySum profile (fun inventory => (numericEquivariantCoReachSinkTable pools profile inventory : Int)) := by
  unfold numericCoReachSinkNativeSum
  rw [← sum_map_nat_cast]
  have callbacks : (fun output => (numericCoReachSinkEvaluate pools profile output : Int)) =
      (fun output => (numericEquivariantCoReachSinkTable pools profile output.multiplicity : Int)) := by
    funext output
    rw [numeric_coreach_sink_evaluate_model]
  change arithmeticProfileInventorySum (numericCycleProfileWeight profile)
    (fun output => (numericCoReachSinkEvaluate pools profile output : Int)) = _
  rw [callbacks, arithmetic_profile_inventory_sum_model (numericCycleProfileWeight profile)
    (fun inventory => (numericEquivariantCoReachSinkTable pools profile inventory : Int))]
  exact (numeric_inventory_sum_arithmetic profile
    (fun inventory => (numericEquivariantCoReachSinkTable pools profile inventory : Int))
    (fun inventory outside => by
      rw [numeric_equivariant_coreach_sink_table_outside_support pools profile inventory outside]
      rfl)).symm

theorem numeric_coreach_sink_native_sum_empty (pools profile : NumericCycleProfile)
    (empty : numericCycleProfileWeight profile = 0) : numericCoReachSinkNativeSum pools profile = 1 := by
  apply Int.ofNat_inj.mp
  rw [numeric_coreach_sink_native_sum_model, numeric_inventory_sum_empty profile empty,
    numeric_equivariant_coreach_sink_table_empty pools profile empty, ite_eq_left rfl]

theorem numeric_coreach_sink_native_sum_profile_invariant (pools first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    numericCoReachSinkNativeSum pools first = numericCoReachSinkNativeSum pools second := by
  apply Int.ofNat_inj.mp
  rw [numeric_coreach_sink_native_sum_model, numeric_coreach_sink_native_sum_model]
  have values : (fun inventory => (numericEquivariantCoReachSinkTable pools first inventory : Int)) =
      (fun inventory => (numericEquivariantCoReachSinkTable pools second inventory : Int)) := by
    funext inventory
    rw [numeric_equivariant_coreach_sink_table_profile_invariant pools pools first second rfl same]
  rw [values]
  exact numeric_inventory_sum_profile_invariant first second same _

def oeisSourceSinkFixedNative (profile : NumericCycleProfile) : Nat :=
  numericCoReachSinkNativeSum unitPoolNumericProfile profile * (if numericCycleProfileWeight profile = 0 then 1 else 2)

theorem oeis_source_sink_fixed_native_empty (profile : NumericCycleProfile)
    (empty : numericCycleProfileWeight profile = 0) : oeisSourceSinkFixedNative profile = 1 := by
  rw [oeisSourceSinkFixedNative, numeric_coreach_sink_native_sum_empty _ profile empty, ite_eq_left empty]

theorem oeis_source_sink_fixed_native_profile_invariant (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) :
    oeisSourceSinkFixedNative first = oeisSourceSinkFixedNative second := by
  unfold oeisSourceSinkFixedNative
  rw [numeric_coreach_sink_native_sum_profile_invariant _ first second same,
    numeric_cycle_profile_weight_invariant first second same]

end ReducibleFlow.Formal


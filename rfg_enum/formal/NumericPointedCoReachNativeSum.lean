module
public import NumericPointedCoReachNative

@[expose] public section

/-! Complete F/G3 native output tables and their exact supported sum.
Unsupported arithmetic inventories contribute proved zeros. -/
namespace ReducibleFlow.Formal

def numericPointedCoReachNativeTable (pools profile : NumericCycleProfile) : List (NumericCycleProfile × Nat) :=
  (arithmeticNumericInventoryProfiles (numericCycleProfileWeight (numericRootPoolProfile profile))).map
    (fun output => (output, numericPointedCoReachEvaluate pools profile output))

theorem numeric_pointed_coreach_complete_native_table (pools profile : NumericCycleProfile) :
    numericPointedCoReachNativeTable pools profile =
      (arithmeticNumericInventoryProfiles (numericCycleProfileWeight (numericRootPoolProfile profile))).map
        (fun output => (output, numericPointedCoReachTable pools profile output.multiplicity)) := by
  apply List.map_congr_left
  intro output _
  rw [numeric_pointed_coreach_evaluate_model]

def numericPointedCoReachNativeSum (pools profile : NumericCycleProfile) : Nat :=
  ((arithmeticNumericInventoryProfiles (numericCycleProfileWeight (numericRootPoolProfile profile))).map
    (numericPointedCoReachEvaluate pools profile)).sum

theorem numeric_pointed_coreach_native_sum_model (pools profile : NumericCycleProfile) :
    (numericPointedCoReachNativeSum pools profile : Int) =
      numericInventorySum (numericRootPoolProfile profile) (fun inventory => (numericPointedCoReachTable pools profile inventory : Int)) := by
  unfold numericPointedCoReachNativeSum
  rw [← sum_map_nat_cast]
  have callbacks : (fun output => (numericPointedCoReachEvaluate pools profile output : Int)) =
      (fun output => (numericPointedCoReachTable pools profile output.multiplicity : Int)) := by
    funext output
    rw [numeric_pointed_coreach_evaluate_model]
  change arithmeticProfileInventorySum (numericCycleProfileWeight (numericRootPoolProfile profile))
    (fun output => (numericPointedCoReachEvaluate pools profile output : Int)) = _
  rw [callbacks, arithmetic_profile_inventory_sum_model (numericCycleProfileWeight (numericRootPoolProfile profile))
    (fun inventory => (numericPointedCoReachTable pools profile inventory : Int))]
  exact (numeric_inventory_sum_arithmetic (numericRootPoolProfile profile)
    (fun inventory => (numericPointedCoReachTable pools profile inventory : Int))
    (fun inventory outside => by
      rw [numeric_pointed_coreach_table_outside_support pools profile inventory outside]
      rfl)).symm


end ReducibleFlow.Formal


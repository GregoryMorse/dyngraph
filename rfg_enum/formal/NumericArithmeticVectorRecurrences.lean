module
public import NumericCycleVectorEnumeration
public import NumericFixedHeaderVectorRecurrences

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem numeric_acyclic_arithmetic_vector_recurrence (profile : NumericCycleProfile)
    (inventory : Nat → Nat) (positive : 0 < numericCycleProfileWeight profile) :
    (numericEquivariantAcyclicTable profile inventory : Int) =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          numericSourceInventoryConvolution (numericCycleSelectedProfile profile selected)
            (numericCycleRemainderProfile profile selected) inventory)).sum :=
  (numeric_acyclic_multiplicity_vector_recurrence profile inventory positive).trans
    (numeric_cycle_vector_arithmetic_integer_sum profile (fun selected =>
      numericCycleSelectionBinomial profile selected *
        numericSourceInventoryConvolution (numericCycleSelectedProfile profile selected)
          (numericCycleRemainderProfile profile selected) inventory))

theorem numeric_reachable_arithmetic_vector_recurrence (pools profile : NumericCycleProfile)
    (inventory : Nat → Nat) :
    (numericEquivariantReachableTable pools profile inventory : Int) =
      (numericEquivariantAcyclicTable profile inventory : Int) * numericPoolInventoryKernel pools profile inventory -
        ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
          numericCycleSelectionBinomial profile selected *
            numericReachedInventoryConvolution pools (numericCycleSelectedProfile profile selected)
              (numericCycleRemainderProfile profile selected) inventory)).sum :=
  (numeric_reachable_multiplicity_vector_recurrence pools profile inventory).trans
    (congrArg (fun residual : Int =>
      (numericEquivariantAcyclicTable profile inventory : Int) * numericPoolInventoryKernel pools profile inventory - residual)
      (numeric_cycle_vector_arithmetic_integer_sum profile (fun selected =>
        numericCycleSelectionBinomial profile selected *
          numericReachedInventoryConvolution pools (numericCycleSelectedProfile profile selected)
            (numericCycleRemainderProfile profile selected) inventory)))

theorem numeric_fixed_header_arithmetic_vector_recurrence (profile : NumericCycleProfile) :
    (numericFixedHeaderTable profile : Int) =
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected *
          ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile selected) : Nat) *
            numericMarkedReturnCoreTable (numericCycleRemainderProfile profile selected)
              (numericCycleSelectedProfile profile selected)))).sum :=
  (numeric_fixed_header_multiplicity_vector_recurrence profile).trans
    (numeric_cycle_vector_arithmetic_integer_sum profile (fun selected =>
      numericCycleSelectionBinomial profile selected *
        ((2 ^ numericCycleProfileCycleCount (numericCycleRemainderProfile profile selected) : Nat) *
          numericMarkedReturnCoreTable (numericCycleRemainderProfile profile selected)
            (numericCycleSelectedProfile profile selected))))

end ReducibleFlow.Formal


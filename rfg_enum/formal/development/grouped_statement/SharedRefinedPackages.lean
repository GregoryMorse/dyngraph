module
public import SharedRefinedModels
public import RefinedTransferPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

theorem shared_refined_record_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) focus width cache record lookup key histogram :
    sharedRefinedRecord cones focus width cache record lookup key histogram=
      refinedRecordMass cones focus width cache record lookup key histogram := by
  simp only [sharedRefinedRecord,refinedRecordMass,scalar_incoming_mass_native]

theorem shared_refined_step_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) focus width cache lookup key histogram :
    sharedRefinedStep cones focus width cache lookup key histogram=
      refinedRawStep cones focus width cache lookup key histogram := by
  letI := scalar_records_finite cones focus (layerRefinedProductionCachePlain cache)
  unfold sharedRefinedStep refinedRawStep
  rw [listing_sum (layerPlainProductionRecordListing cones focus (layerRefinedProductionCachePlain cache))]
  simp only [shared_refined_record_native]

theorem shared_refined_fuel_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) focus width fuel :
    sharedRefinedFuel cones focus width fuel=refinedTransferFuel cones focus width fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change (fun cache key histogram => refinedTransferZero cones cache key histogram +
      sharedRefinedStep cones focus width cache (sharedRefinedFuel cones focus width fuel) key histogram)=_
    rw [ih]
    funext cache key histogram
    exact congrArg (fun value => refinedTransferZero cones cache key histogram+value)
      (shared_refined_step_native cones focus width cache _ key histogram)

theorem shared_refined_value_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) focus width cache key histogram :
    sharedRefinedValue cones focus width cache key histogram=refinedTransferValue cones focus width cache key histogram := by
  simp only [sharedRefinedValue,refinedTransferValue,shared_refined_fuel_native]

theorem shared_refined_values_native {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) focus width :
    sharedRefinedValue cones focus width=refinedTransferValue cones focus width := by
  funext cache key histogram
  exact shared_refined_value_native cones focus width cache key histogram

theorem shared_refined_root_native {C : Type u} {F : Type} [DecidableEq C]
    (cones : FiniteListing C) (frees : FiniteListing F) forest allowed ret key histogram :
    sharedRefinedRoot cones frees forest allowed ret key histogram=
      refinedTransferRoot cones frees forest allowed ret key histogram := by
  simp only [sharedRefinedRoot,refinedTransferRoot,shared_refined_value_native]

/-- Every recurrence, fuel, arbitrary-continuation and full physical root
assertion is equivalent, with no validity hypothesis removed. -/
theorem shared_refined_specification_iff :
    SharedRefinedSpecification.{u} ↔ RefinedTransferSpecification.{u} := by
  constructor
  · intro h
    constructor
    · intro C inst cones focus acyclic width cache valid key histogram
      have result := h.recurrence cones focus acyclic width cache valid key histogram
      simpa only [shared_refined_value_native,shared_refined_step_native,shared_refined_values_native] using result
    · intro C inst cones focus acyclic width fuel cache valid key histogram enough
      have result := h.fuel cones focus acyclic width fuel cache valid key histogram enough
      simpa only [shared_refined_fuel_native,shared_refined_value_native] using result
    · intro C inst cones focus width cache valid first second same key histogram
      have result := h.smaller cones focus width cache valid first second same key histogram
      simpa only [shared_refined_step_native] using result
    · intro C F inst cones frees forest allowed ret key histogram
      have result := h.root cones frees forest allowed ret key histogram
      simpa only [shared_refined_root_native] using result
  · intro h
    constructor
    · intro C inst cones focus acyclic width cache valid key histogram
      simpa only [shared_refined_value_native,shared_refined_step_native,shared_refined_values_native]
        using h.recurrence cones focus acyclic width cache valid key histogram
    · intro C inst cones focus acyclic width fuel cache valid key histogram enough
      simpa only [shared_refined_fuel_native,shared_refined_value_native]
        using h.fuel cones focus acyclic width fuel cache valid key histogram enough
    · intro C inst cones focus width cache valid first second same key histogram
      simpa only [shared_refined_step_native] using h.smaller cones focus width cache valid first second same key histogram
    · intro C F inst cones frees forest allowed ret key histogram
      simpa only [shared_refined_root_native] using h.root cones frees forest allowed ret key histogram

theorem shared_refined_package : SharedRefinedSpecification.{u} :=
  shared_refined_specification_iff.mpr refined_transfer_package

end ReducibleFlow.Statement

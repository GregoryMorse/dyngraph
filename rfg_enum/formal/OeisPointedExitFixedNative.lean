module
public import NumericPointedCoReachNativeSum
public import OeisSourceSinkFixedNative
public import OeisRootedOrbitArithmetic
public import ActualLoopProfileExponents

@[expose] public section

/-! The literal R2 fixed count uses the genuine W/G3 evaluations. Both
distinguished endpoints are omitted from its outer cycle partition. -/
namespace ReducibleFlow.Formal

variable {V : Type}

def oeisPointedExitFixedNative (profile : NumericCycleProfile) : Int :=
  (numericFixedHeaderEvaluate (numericRootPoolProfile profile) : Int) +
    ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
      numericCycleSelectionBinomial profile selected *
        ((numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) : Int) *
          (numericPointedCoReachNativeSum (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
            (numericCycleRemainderProfile profile selected) : Int)))).sum

theorem oeis_pointed_exit_fixed_native_model (profile : NumericCycleProfile) :
    oeisPointedExitFixedNative profile = numericRootedExitArithmeticCount profile := by
  unfold oeisPointedExitFixedNative numericRootedExitArithmeticCount
  rw [numeric_fixed_header_evaluate_model, numeric_cycle_vector_arithmetic_integer_sum]
  apply congrArg (fun residual : Int => (numericFixedHeaderTable (numericRootPoolProfile profile) : Int) + residual)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [numeric_fixed_header_evaluate_model, numeric_pointed_coreach_native_sum_model]

theorem oeis_pointed_exit_fixed_source_zero_guard (profile : NumericCycleProfile) :
    (numericFixedHeaderEvaluate (numericRootPoolProfile profile) : Int) +
      ((numericCycleVectorArithmeticListing profile).elements.map (fun selected =>
        if numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) = 0 then 0 else
          numericCycleSelectionBinomial profile selected *
            ((numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) : Int) *
              (numericPointedCoReachNativeSum (numericRootPoolProfile (numericCycleSelectedProfile profile selected))
                (numericCycleRemainderProfile profile selected) : Int)))).sum = oeisPointedExitFixedNative profile := by
  apply congrArg (fun residual : Int => (numericFixedHeaderEvaluate (numericRootPoolProfile profile) : Int) + residual)
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  by_cases zero : numericFixedHeaderEvaluate (numericCycleSelectedProfile profile selected) = 0
  · rw [ite_eq_left zero, zero, Int.natCast_zero, Int.zero_mul, Int.mul_zero]
  · rw [ite_eq_right zero]

def oeisPointedExitFixedWithLoops (loops : Bool) (profile : NumericCycleProfile) : Nat :=
  (oeisPointedExitFixedNative profile).toNat * (if loops then 2 ^ (numericCycleProfileCycleCount profile + 2) else 1)

noncomputable def oeisPointedExitNestedProfile (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h t : V) (away : t ≠ h)
    (fixedH : permutation.forward h = h) (fixedT : permutation.forward t = t) : NumericCycleProfile :=
  actualPermutationNumericProfile
    (subtypeListing (subtypeListing vertices (fun v => v ≠ h))
      (fun v => v ≠ (⟨t, away⟩ : RootComplement h)))
    (fixedRootComplementPermutation (fixedRootComplementPermutation permutation h fixedH)
      (⟨t, away⟩ : RootComplement h) (Subtype.ext fixedT))

theorem oeis_pointed_exit_nested_marked_inventory (vertices : FiniteListing V)
    (labels : RootExitFixingLabelIso (h : V) (t : V)) (away : t ≠ h) :
    (oeisPointedExitNestedProfile vertices labels.val h t away labels.property.1 labels.property.2).multiplicity =
      rootExitFixingCycleInventory vertices h t labels := by
  let first := subtypeListing vertices (fun v => v ≠ h)
  let endpoint : RootComplement h := ⟨t, away⟩
  let middle := subtypeListing first (fun v => v ≠ endpoint)
  let restricted := fixedRootComplementPermutation (fixedRootComplementPermutation labels.val h labels.property.1)
    endpoint (Subtype.ext labels.property.2)
  let unmarked := markedComplementListing vertices (fun v => v = h ∨ v = t)
  let mask := markedComplementPermutation labels.val (fun v => v = h ∨ v = t) (rootExitFixingMarkedPoints h t labels)
  let rename : LabelIso {v : RootComplement h // v ≠ endpoint} {v : V // ¬ (v = h ∨ v = t)} := {
    forward := fun v => ⟨v.val.val, fun same => same.elim v.val.property (fun same => v.property (Subtype.ext same))⟩
    backward := fun v => ⟨⟨v.val, fun same => v.property (Or.inl same)⟩,
      fun same => v.property (Or.inr (congrArg Subtype.val same))⟩
    left_inverse := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inverse := fun _ => Subtype.ext rfl }
  exact permutation_orbit_inventory_relabel middle unmarked rename restricted mask (fun _ => Subtype.ext rfl)

theorem oeis_pointed_exit_actual_loopless_fixed_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (h t : V) (away : t ≠ h)
    (fixedH : permutation.forward h = h) (fixedT : permutation.forward t = t) :
    (rootedGraphInvariantListing vertices (fun E => Loopless E ∧ RootedExit h t E) permutation).elements.length =
      (oeisPointedExitFixedNative (oeisPointedExitNestedProfile vertices permutation h t away fixedH fixedT)).toNat := by
  rw [oeis_pointed_exit_fixed_native_model, oeisPointedExitNestedProfile,
    ← actual_rooted_exit_fixed_arithmetic_count vertices permutation h fixedH t fixedT away, Int.toNat_natCast]

theorem oeis_pointed_exit_actual_loopy_fixed_count (vertices : FiniteListing V)
    (h t : V) (away : t ≠ h) (labels : RootExitFixingLabelIso h t) :
    (rootedGraphInvariantListing vertices (RootedExit h t) labels.val).elements.length =
      oeisPointedExitFixedWithLoops true
        (oeisPointedExitNestedProfile vertices labels.val h t away labels.property.1 labels.property.2) := by
  let complement := markedComplementListing vertices (fun v => v = h ∨ v = t)
  let restricted := markedComplementPermutation labels.val (fun v => v = h ∨ v = t) (rootExitFixingMarkedPoints h t labels)
  have factor := actual_rooted_exit_loop_profile_factor vertices labels.val h t labels.property.1 labels.property.2 away
    (permutationOrbitListing complement restricted) (finiteOrbitPeriod complement restricted)
    (finite_orbit_period_positive complement restricted) (finitePermutationCycleAtlas complement restricted)
  rw [oeis_pointed_exit_actual_loopless_fixed_count vertices labels.val h t away labels.property.1 labels.property.2,
    ← actual_numeric_cycle_profile_cycle_count] at factor
  have count := numeric_cycle_profile_cycle_count_invariant
    (oeisPointedExitNestedProfile vertices labels.val h t away labels.property.1 labels.property.2)
    (actualPermutationNumericProfile complement restricted) (oeis_pointed_exit_nested_marked_inventory vertices labels away)
  rw [← count] at factor
  exact factor

theorem oeis_pointed_exit_partition_native_fixed_count (vertices : FiniteListing V) (loops : Bool)
    (h t : V) (away : t ≠ h)
    (partition : CyclePartition (markedComplementListing vertices (fun v => v = h ∨ v = t)).elements.length) :
    rootExitFixingCyclePartitionFixedCount vertices h t
      (if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E) partition =
        oeisPointedExitFixedWithLoops loops (cyclePartitionNumericProfile _ partition) := by
  let cycleClass := (rootExitFixingCycleClassPartitionLabels vertices h t).backward partition
  let labels := finiteTagImageRepresentative (rootExitFixingCycleInventory vertices h t) cycleClass
  let middle := subtypeListing (subtypeListing vertices (fun v => v ≠ h))
    (fun v => v ≠ (⟨t, away⟩ : RootComplement h))
  let restricted := fixedRootComplementPermutation (fixedRootComplementPermutation labels.val h labels.property.1)
    (⟨t, away⟩ : RootComplement h) (Subtype.ext labels.property.2)
  have inventory : rootExitFixingCycleInventory vertices h t labels = partition.val :=
    finite_tag_image_representative_tag (rootExitFixingCycleInventory vertices h t) cycleClass
  have same : (actualPermutationNumericProfile middle restricted).multiplicity = partition.val :=
    (oeis_pointed_exit_nested_marked_inventory vertices labels away).trans inventory
  have size := numeric_cycle_profile_weight_invariant (actualPermutationNumericProfile middle restricted)
    (cyclePartitionNumericProfile _ partition) same
  rw [actual_permutation_numeric_profile_weight, cycle_partition_numeric_profile_weight] at size
  have profile : oeisPointedExitNestedProfile vertices labels.val h t away labels.property.1 labels.property.2 =
      cyclePartitionNumericProfile _ partition := oeis_numeric_cycle_profile_ext size same
  cases loops with
  | false =>
    exact (oeis_pointed_exit_actual_loopless_fixed_count vertices labels.val h t away labels.property.1 labels.property.2).trans
      ((congrArg (fun profile => (oeisPointedExitFixedNative profile).toNat) profile).trans (Nat.mul_one _).symm)
  | true =>
    exact (oeis_pointed_exit_actual_loopy_fixed_count vertices h t away labels).trans
      (congrArg (oeisPointedExitFixedWithLoops true) profile)

end ReducibleFlow.Formal


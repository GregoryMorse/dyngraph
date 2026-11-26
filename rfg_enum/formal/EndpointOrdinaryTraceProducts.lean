module
public import CiSourceOrdinaryNormalization
public import RationalExponential

@[expose] public section

/-! Actual complete profile CLASS traces under ordinary normalization.
Whole CI trace products and genuine positive/signed Strong SET inverse. -/
namespace ReducibleFlow.Formal

noncomputable def endpointOrdinaryContentTrace (value : NumericCycleProfile → Int) (n : Nat) : Rat :=
  mkRat (ciSourceRowTotal (ggfProfileTable (endpointClassProfileSeries value) n)) (Factorial n)

theorem endpoint_profile_levels_ordinary_trace (value : NumericCycleProfile → Int) (bound n : Nat) (bounded : n < bound) :
    ciSourceOrdinaryCoefficient (ggfProfileLevels (endpointClassProfileSeries value) bound) n = endpointOrdinaryContentTrace value n := by
  unfold ciSourceOrdinaryCoefficient endpointOrdinaryContentTrace
  rw [ggf_profile_levels_getter _ bound n bounded]

theorem endpoint_ci_actual_class_table_all_keys (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (leftBound rightBound n : Nat) (bounded : n < min leftBound rightBound) (key : List Nat) :
    weightedTableLookup ((ciSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD n []) key =
      weightedTableLookup (ggfProfileTable (endpointClassProfileSeries (endpointCiProfileProduct left right)) n) key := by
  classical
  have nativeBound : n < min (ggfProfileLevels (endpointClassProfileSeries left) leftBound).length
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound).length := by
    simpa only [ggf_profile_levels_length] using bounded
  have unique := ci_source_multiply_output_unique _ _ n nativeBound
  have lookup := ggf_dictionary_lookup_model _ key unique
  refine lookup.symm.trans ?_
  by_cases represented : ∃ output : CyclePartition n, unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) = key
  · obtain ⟨output, same⟩ := represented
    subst key
    have count := endpoint_ci_native_whole_selection_model left right (by
      intro a b c d ac bd
      rw [leftInv a c ac, rightInv b d bd]) leftBound rightBound n bounded output
    exact count.trans (ggf_profile_table_whole_supported_getter (endpointClassProfileSeries (endpointCiProfileProduct left right)) n output).symm
  · have absent : ∀ output : CyclePartition n, unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ≠ key :=
      fun output same => represented ⟨output, same⟩
    exact (endpoint_ci_native_unsupported_zero left right leftBound rightBound n bounded key absent).trans
      (ci_profile_table_whole_unsupported_zero _ n key absent).symm

theorem endpoint_ci_actual_class_table_entire_row (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (leftBound rightBound n : Nat) (bounded : n < min leftBound rightBound) :
    ciSourceRowTotal ((ciSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD n []) =
      ciSourceRowTotal (ggfProfileTable (endpointClassProfileSeries (endpointCiProfileProduct left right)) n) := by
  have observed := weighted_table_lookup_observation_ext _ _
    (endpoint_ci_actual_class_table_all_keys left right leftInv rightInv leftBound rightBound n bounded) (fun _ => 1)
  rw [ci_source_row_total_observation, ci_source_row_total_observation] at observed
  exact observed

theorem endpoint_whole_ordinary_trace_ci_product (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b) :
    endpointOrdinaryContentTrace (endpointCiProfileProduct left right) =
      rationalSeriesProduct (endpointOrdinaryContentTrace left) (endpointOrdinaryContentTrace right) := by
  funext n
  let first := ggfProfileLevels (endpointClassProfileSeries left) (n + 1)
  let second := ggfProfileLevels (endpointClassProfileSeries right) (n + 1)
  have bounded : n < min (n + 1) (n + 1) := by omega
  have nativeBound : n < min first.length second.length := by
    simp only [first, second, ggf_profile_levels_length]
    exact bounded
  have row := endpoint_ci_actual_class_table_entire_row left right leftInv rightInv (n + 1) (n + 1) n bounded
  have normalized := congrArg (fun value : Int => mkRat value (Factorial n)) row
  have firstTrace : RationalSeriesAgreeThrough n (ciSourceOrdinaryCoefficient first) (endpointOrdinaryContentTrace left) :=
    fun i within => endpoint_profile_levels_ordinary_trace left (n + 1) i (by omega)
  have secondTrace : RationalSeriesAgreeThrough n (ciSourceOrdinaryCoefficient second) (endpointOrdinaryContentTrace right) :=
    fun i within => endpoint_profile_levels_ordinary_trace right (n + 1) i (by omega)
  exact normalized.symm.trans ((ci_source_ordinary_native_product first second n nativeBound).trans
    (rational_product_prefix_congr n _ _ _ _ firstTrace secondTrace))

theorem endpoint_ordinary_trace_unit : endpointOrdinaryContentTrace endpointProfileUnit = rationalSeriesOne := by
  funext n
  unfold endpointOrdinaryContentTrace ciSourceRowTotal ggfProfileTable endpointClassProfileSeries endpointProfileUnit
  simp only [List.map_map, Function.comp_def, cycle_partition_numeric_profile_weight]
  by_cases empty : n = 0
  · subst n
    simp only [ggf_actual_empty_profile_class, Int.natCast_one]
    rfl
  · simp only [ite_eq_right empty, Int.mul_zero]
    rw [sum_map_zero_integer]
    change mkRat 0 (Factorial n) = rationalSeriesOne n
    rw [rationalSeriesOne, ite_eq_right empty]
    change mkRat 0 (Factorial n) = mkRat 0 1
    exact (Rat.mkRat_eq_iff (factorial_nonzero n) (by omega)).mpr (by simp only [Int.zero_mul])

theorem endpoint_actual_signed_positive_ordinary_inverse (loops : Bool) :
    rationalSeriesProduct (endpointOrdinaryContentTrace (endpointSignedSetContent loops))
      (endpointOrdinaryContentTrace (endpointPositiveSetContent loops)) = rationalSeriesOne := by
  have product := endpoint_whole_ordinary_trace_ci_product (endpointSignedSetContent loops) (endpointPositiveSetContent loops)
    (endpoint_signed_set_content_inventory_invariant loops) (endpoint_positive_set_content_inventory_invariant loops)
  have unit : endpointCiProfileProduct (endpointSignedSetContent loops) (endpointPositiveSetContent loops) = endpointProfileUnit :=
    funext (endpoint_ci_signed_positive_whole_inverse loops)
  rw [unit, endpoint_ordinary_trace_unit] at product
  exact product.symm

theorem endpoint_actual_positive_signed_ordinary_inverse (loops : Bool) :
    rationalSeriesProduct (endpointOrdinaryContentTrace (endpointPositiveSetContent loops))
      (endpointOrdinaryContentTrace (endpointSignedSetContent loops)) = rationalSeriesOne := by
  have product := endpoint_whole_ordinary_trace_ci_product (endpointPositiveSetContent loops) (endpointSignedSetContent loops)
    (endpoint_positive_set_content_inventory_invariant loops) (endpoint_signed_set_content_inventory_invariant loops)
  have unit : endpointCiProfileProduct (endpointPositiveSetContent loops) (endpointSignedSetContent loops) = endpointProfileUnit :=
    funext (endpoint_ci_positive_signed_whole_inverse loops)
  rw [unit, endpoint_ordinary_trace_unit] at product
  exact product.symm

end ReducibleFlow.Formal


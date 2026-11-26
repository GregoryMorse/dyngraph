module
public import EndpointOrdinaryTraceProducts
public import GgfSourceConvolutionObservation
public import EndpointPointingProductLaws
public import PositiveStrongSetEulerNative

@[expose] public section

/-! Complete native operands for the literal doubly-pointed composition.
Every signed/unsupported dictionary key and every row through the bound is retained. -/
namespace ReducibleFlow.Formal

noncomputable def EndpointNativeTableModels (bound : Nat) (data : List GgfWordTable)
    (value : NumericCycleProfile → Int) : Prop :=
  data.length = bound + 1 ∧ ∀ row, row ≤ bound → ∀ key,
    weightedTableLookup (data.getD row []) key =
      weightedTableLookup (ggfProfileTable (endpointClassProfileSeries value) row) key

theorem endpoint_ggf_actual_class_table_all_keys (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (leftBound rightBound n : Nat) (bounded : n < min leftBound rightBound) (key : List Nat) :
    weightedTableLookup ((ggfSourceMultiply (ggfProfileLevels (endpointClassProfileSeries left) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound)).getD n []) key =
      weightedTableLookup (ggfProfileTable (endpointClassProfileSeries (endpointGgfProfileProduct left right)) n) key := by
  classical
  have nativeBound : n < min (ggfProfileLevels (endpointClassProfileSeries left) leftBound).length
      (ggfProfileLevels (endpointClassProfileSeries right) rightBound).length := by
    simpa only [ggf_profile_levels_length] using bounded
  have unique := ggf_source_multiply_output_unique _ _ n nativeBound
  refine (ggf_dictionary_lookup_model _ key unique).symm.trans ?_
  by_cases represented : ∃ output : CyclePartition n, unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) = key
  · obtain ⟨output, same⟩ := represented
    subst key
    exact (endpoint_ggf_native_whole_selection_model left right leftInv rightInv leftBound rightBound n bounded output).trans
      (ggf_profile_table_whole_supported_getter (endpointClassProfileSeries (endpointGgfProfileProduct left right)) n output).symm
  · have absent : ∀ output : CyclePartition n, unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ≠ key :=
      fun output same => represented ⟨output, same⟩
    exact (endpoint_ggf_native_unsupported_zero left right leftBound rightBound n bounded key absent).trans
      (ci_profile_table_whole_unsupported_zero _ n key absent).symm

theorem endpoint_native_ci_product_models (bound : Nat) (first second : List GgfWordTable)
    (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (firstModel : EndpointNativeTableModels bound first left)
    (secondModel : EndpointNativeTableModels bound second right) :
    EndpointNativeTableModels bound (ciSourceMultiply first second) (endpointCiProfileProduct left right) := by
  refine ⟨?_, ?_⟩
  · rw [ci_source_multiply_length, firstModel.1, secondModel.1, Nat.min_self]
  · intro row bounded key
    have nativeBound : row < min first.length second.length := by rw [firstModel.1, secondModel.1]; omega
    have referenceBound : row < min (bound + 1) (bound + 1) := by omega
    have firstSame : ∀ i, i ≤ row → ∀ word, weightedTableLookup (first.getD i []) word =
        weightedTableLookup ((ggfProfileLevels (endpointClassProfileSeries left) (bound + 1)).getD i []) word := by
      intro i within word
      rw [ggf_profile_levels_getter _ _ i (by omega)]
      exact firstModel.2 i (by omega) word
    have secondSame : ∀ i, i ≤ row → ∀ word, weightedTableLookup (second.getD i []) word =
        weightedTableLookup ((ggfProfileLevels (endpointClassProfileSeries right) (bound + 1)).getD i []) word := by
      intro i within word
      rw [ggf_profile_levels_getter _ _ i (by omega)]
      exact secondModel.2 i (by omega) word
    rw [← ggf_dictionary_lookup_model _ key (ci_source_multiply_output_unique _ _ row nativeBound),
      ci_source_multiply_native_getter _ _ row nativeBound key]
    have same := ci_source_convolution_complete_lookup_ext _ _ _ _ row firstSame secondSame key
    refine same.trans ?_
    rw [← ci_source_multiply_native_getter _ _ row (by simpa only [ggf_profile_levels_length] using referenceBound) key,
      ggf_dictionary_lookup_model _ key (ci_source_multiply_output_unique _ _ row
        (by simpa only [ggf_profile_levels_length] using referenceBound))]
    exact endpoint_ci_actual_class_table_all_keys left right leftInv rightInv _ _ row referenceBound key

theorem endpoint_native_ggf_product_models (bound : Nat) (first second : List GgfWordTable)
    (left right : NumericCycleProfile → Int)
    (leftInv : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInv : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (firstModel : EndpointNativeTableModels bound first left)
    (secondModel : EndpointNativeTableModels bound second right) :
    EndpointNativeTableModels bound (ggfSourceMultiply first second) (endpointGgfProfileProduct left right) := by
  refine ⟨?_, ?_⟩
  · rw [ggf_source_multiply_length, firstModel.1, secondModel.1, Nat.min_self]
  · intro row bounded key
    have nativeBound : row < min first.length second.length := by rw [firstModel.1, secondModel.1]; omega
    have referenceBound : row < min (bound + 1) (bound + 1) := by omega
    have firstSame : ∀ i, i ≤ row → ∀ word, weightedTableLookup (first.getD i []) word =
        weightedTableLookup ((ggfProfileLevels (endpointClassProfileSeries left) (bound + 1)).getD i []) word := by
      intro i within word
      rw [ggf_profile_levels_getter _ _ i (by omega)]
      exact firstModel.2 i (by omega) word
    have secondSame : ∀ i, i ≤ row → ∀ word, weightedTableLookup (second.getD i []) word =
        weightedTableLookup ((ggfProfileLevels (endpointClassProfileSeries right) (bound + 1)).getD i []) word := by
      intro i within word
      rw [ggf_profile_levels_getter _ _ i (by omega)]
      exact secondModel.2 i (by omega) word
    rw [← ggf_dictionary_lookup_model _ key (ggf_source_multiply_output_unique _ _ row nativeBound),
      ggf_source_multiply_native_getter _ _ row nativeBound key]
    have same := ggf_source_convolution_complete_lookup_ext _ _ _ _ row firstSame secondSame key
    refine same.trans ?_
    rw [← ggf_source_multiply_native_getter _ _ row (by simpa only [ggf_profile_levels_length] using referenceBound) key,
      ggf_dictionary_lookup_model _ key (ggf_source_multiply_output_unique _ _ row
        (by simpa only [ggf_profile_levels_length] using referenceBound))]
    exact endpoint_ggf_actual_class_table_all_keys left right leftInv rightInv _ _ row referenceBound key

theorem endpoint_native_mark_class_table (factor : List Nat → Nat) (value : NumericCycleProfile → Int) (row : Nat) :
    ciSourceMarkTable factor (ggfProfileTable (endpointClassProfileSeries value) row) =
      ggfProfileTable (endpointClassProfileSeries (fun profile => value profile * (factor (unrestrictedCycleProfileWord profile) : Int))) row := by
  unfold ciSourceMarkTable ggfProfileTable endpointClassProfileSeries
  rw [List.map_map]
  apply List.map_congr_left
  intro partition _
  dsimp only [Function.comp_def]
  rw [Int.mul_assoc]

theorem endpoint_native_mark_models (bound : Nat) (factor : List Nat → Nat)
    (data : List GgfWordTable) (value : NumericCycleProfile → Int)
    (model : EndpointNativeTableModels bound data value) :
    EndpointNativeTableModels bound (ciSourceMark factor data)
      (fun profile => value profile * (factor (unrestrictedCycleProfileWord profile) : Int)) := by
  refine ⟨by rw [ci_source_mark_length]; exact model.1, ?_⟩
  intro row bounded key
  rw [ci_source_mark_complete_row, ci_source_mark_table_weighted_lookup, model.2 row bounded key,
    ← endpoint_native_mark_class_table, ci_source_mark_table_weighted_lookup]

theorem endpoint_native_whole_ordinary_models (bound : Nat) (data : List GgfWordTable)
    (value : NumericCycleProfile → Int) (model : EndpointNativeTableModels bound data value) :
    RationalPolynomialModels bound (unlabeledOgfSource data) (endpointOrdinaryContentTrace value) := by
  refine ⟨by rw [unlabeled_ogf_source_length]; exact model.1, ?_⟩
  intro row bounded
  change (unlabeledOgfSource data).getD row 0 = endpointOrdinaryContentTrace value row
  rw [ci_source_unlabeled_ogf_getter _ row (by rw [model.1]; omega)]
  have observed := weighted_table_lookup_observation_ext _ _ (model.2 row bounded) (fun _ => 1)
  rw [ci_source_row_total_observation, ci_source_row_total_observation] at observed
  exact congrArg (fun total : Int => mkRat total (Factorial row)) observed

end ReducibleFlow.Formal


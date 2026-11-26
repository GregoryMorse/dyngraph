module
public import EndpointNormalizedProfileSelections

@[expose] public section

/-! BOTH whole cycle-selection-vector/supported split-profile maps, with
literal masses and merged output inventories. Every source profile pair
contributing to a CI/GGF column occurs exactly once, including empty cases. -/
namespace ReducibleFlow.Formal

noncomputable def endpointProfilePartition (size : Nat) (profile : NumericCycleProfile)
    (sameSize : numericCycleProfileWeight profile = size) : CyclePartition size :=
  sccSourceReindexPartition ((numeric_cycle_profile_vertex_weight profile).trans sameSize)
    (actualCyclePartition (numericCycleProfileVertexListing profile) (numericCycleProfilePermutation profile))

theorem endpoint_profile_partition_inventory (size : Nat) (profile : NumericCycleProfile)
    (sameSize : numericCycleProfileWeight profile = size) :
    (endpointProfilePartition size profile sameSize).val = profile.multiplicity :=
  numeric_cycle_profile_permutation_inventory profile

abbrev EndpointSupportedSplitProfile {size : Nat} (output : CyclePartition size) :=
  {split : SccSourceSplitProfile size //
    (numericCycleProfileSum (cyclePartitionNumericProfile split.fst.val split.snd.snd)
      (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)).multiplicity = output.val}

def endpointSupportedSplitVector {size : Nat} (output : CyclePartition size) (data : EndpointSupportedSplitProfile output) :
    NumericCycleSelectionVector (cyclePartitionNumericProfile size output) :=
  fun length => ⟨data.val.snd.snd.val length.val, by
    have whole := congrFun data.property length.val
    change data.val.snd.snd.val length.val + data.val.snd.fst.val length.val = output.val length.val at whole
    change data.val.snd.snd.val length.val < output.val length.val + 1
    omega⟩

theorem endpoint_supported_split_selected_inventory {size : Nat} (output : CyclePartition size) (data : EndpointSupportedSplitProfile output) :
    (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data)).multiplicity =
      data.val.snd.snd.val := by
  funext length
  by_cases within : length ≤ size
  · exact (numeric_cycle_selection_multiplicity_at (cyclePartitionNumericProfile size output)
      (endpointSupportedSplitVector output data) ⟨length, by change length < size + 1; omega⟩).trans rfl
  · exact (numeric_cycle_selection_multiplicity_outside (cyclePartitionNumericProfile size output)
      (endpointSupportedSplitVector output data) length (by change size < length; omega)).trans
      (data.val.snd.snd.property.2.1 length (by have bound := data.val.fst.isLt; omega)).symm

theorem endpoint_supported_split_remainder_inventory {size : Nat} (output : CyclePartition size) (data : EndpointSupportedSplitProfile output) :
    (numericCycleRemainderProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data)).multiplicity =
      data.val.snd.fst.val := by
  funext length
  have selected := congrFun (endpoint_supported_split_selected_inventory output data) length
  have numeric := numeric_selection_profile_multiplicity_split (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data) length
  have actual := congrFun data.property length
  change data.val.snd.snd.val length + data.val.snd.fst.val length = output.val length at actual
  change _ + _ = output.val length at numeric
  omega

noncomputable def endpointVectorSupportedSplit {size : Nat} (output : CyclePartition size)
    (vector : NumericCycleSelectionVector (cyclePartitionNumericProfile size output)) : EndpointSupportedSplitProfile output := by
  let profile := cyclePartitionNumericProfile size output
  let left := numericCycleSelectedProfile profile vector
  let right := numericCycleRemainderProfile profile vector
  have split := numeric_selection_profile_weight_split profile vector
  have whole := cycle_partition_numeric_profile_weight size output
  change numericCycleProfileWeight left + numericCycleProfileWeight right = numericCycleProfileWeight profile at split
  change numericCycleProfileWeight profile = size at whole
  have bounded : numericCycleProfileWeight left < size + 1 := by omega
  have rightSize : numericCycleProfileWeight right = size - numericCycleProfileWeight left := by omega
  let first := endpointProfilePartition (numericCycleProfileWeight left) left rfl
  let second := endpointProfilePartition (size - numericCycleProfileWeight left) right rightSize
  refine ⟨⟨⟨numericCycleProfileWeight left, bounded⟩, second, first⟩, ?_⟩
  funext length
  change first.val length + second.val length = output.val length
  have one := congrFun (endpoint_profile_partition_inventory (numericCycleProfileWeight left) left rfl) length
  have two := congrFun (endpoint_profile_partition_inventory (size - numericCycleProfileWeight left) right rightSize) length
  exact (congrArg (fun n : Nat => n + second.val length) one).trans
    ((congrArg (fun n : Nat => left.multiplicity length + n) two).trans
      (numeric_selection_profile_multiplicity_split profile vector length))

theorem endpoint_vector_supported_split_selected_inventory {size : Nat} (output : CyclePartition size)
    (vector : NumericCycleSelectionVector (cyclePartitionNumericProfile size output)) :
    (endpointVectorSupportedSplit output vector).val.snd.snd.val =
      (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) vector).multiplicity :=
  endpoint_profile_partition_inventory _ _ rfl

theorem endpoint_vector_supported_split_remainder_inventory {size : Nat} (output : CyclePartition size)
    (vector : NumericCycleSelectionVector (cyclePartitionNumericProfile size output)) :
    (endpointVectorSupportedSplit output vector).val.snd.fst.val =
      (numericCycleRemainderProfile (cyclePartitionNumericProfile size output) vector).multiplicity :=
  by
    have split := numeric_selection_profile_weight_split (cyclePartitionNumericProfile size output) vector
    have whole := cycle_partition_numeric_profile_weight size output
    have rightSize : numericCycleProfileWeight (numericCycleRemainderProfile (cyclePartitionNumericProfile size output) vector) =
        size - numericCycleProfileWeight (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) vector) := by omega
    exact endpoint_profile_partition_inventory _ _ rightSize

theorem endpoint_split_profile_ext {size : Nat} (first second : SccSourceSplitProfile size)
    (sameIndex : first.fst.val = second.fst.val) (sameLeft : first.snd.snd.val = second.snd.snd.val)
    (sameRight : first.snd.fst.val = second.snd.fst.val) : first = second := by
  rcases first with ⟨i, right, left⟩
  rcases second with ⟨j, otherRight, otherLeft⟩
  have same : i = j := Fin.ext sameIndex
  cases same
  exact congrArg (Sigma.mk i) (Prod.ext (Subtype.ext sameRight) (Subtype.ext sameLeft))

theorem endpoint_supported_vector_split_inverse {size : Nat} (output : CyclePartition size) (data : EndpointSupportedSplitProfile output) :
    endpointVectorSupportedSplit output (endpointSupportedSplitVector output data) = data := by
  apply Subtype.ext
  apply endpoint_split_profile_ext
  · exact (numeric_cycle_profile_weight_invariant _ _ (endpoint_supported_split_selected_inventory output data)).trans
      (cycle_partition_numeric_profile_weight data.val.fst.val data.val.snd.snd)
  · exact (endpoint_vector_supported_split_selected_inventory output _).trans (endpoint_supported_split_selected_inventory output data)
  · exact (endpoint_vector_supported_split_remainder_inventory output _).trans (endpoint_supported_split_remainder_inventory output data)

theorem endpoint_vector_supported_split_inverse {size : Nat} (output : CyclePartition size)
    (vector : NumericCycleSelectionVector (cyclePartitionNumericProfile size output)) :
    endpointSupportedSplitVector output (endpointVectorSupportedSplit output vector) = vector := by
  funext length
  apply Fin.ext
  exact (congrFun (endpoint_vector_supported_split_selected_inventory output vector) length.val).trans
    (numeric_selected_profile_multiplicity_at (cyclePartitionNumericProfile size output) vector length)

noncomputable def endpointSupportedSplitLabels {size : Nat} (output : CyclePartition size) :
    LabelIso (EndpointSupportedSplitProfile output) (NumericCycleSelectionVector (cyclePartitionNumericProfile size output)) where
  forward := endpointSupportedSplitVector output
  backward := endpointVectorSupportedSplit output
  left_inverse := endpoint_supported_vector_split_inverse output
  right_inverse := endpoint_vector_supported_split_inverse output

noncomputable def endpointSupportedSplitProfileListing (size : Nat) (output : CyclePartition size) :
    FiniteListing (EndpointSupportedSplitProfile output) :=
  subtypeListing (sccSourceSplitProfileListing size) _

noncomputable def endpointMergedSplitPartition {size : Nat} (split : SccSourceSplitProfile size) : CyclePartition size :=
  endpointProfilePartition size
    (numericCycleProfileSum (cyclePartitionNumericProfile split.fst.val split.snd.snd)
      (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)) (by
    rw [numeric_cycle_profile_sum_weight, cycle_partition_numeric_profile_weight, cycle_partition_numeric_profile_weight]
    have within := split.fst.isLt
    omega)

theorem endpoint_split_merged_source_column {size : Nat} (split : SccSourceSplitProfile size) :
    sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile split.fst.val split.snd.snd) ++
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)) =
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile size (endpointMergedSplitPartition split)) := by
  have sameSize : numericCycleProfileWeight
      (numericCycleProfileSum (cyclePartitionNumericProfile split.fst.val split.snd.snd)
        (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)) = size := by
    rw [numeric_cycle_profile_sum_weight, cycle_partition_numeric_profile_weight, cycle_partition_numeric_profile_weight]
    have within := split.fst.isLt
    omega
  exact (ggf_source_sorted_profile_column _ _).trans
    (ggf_profile_word_inventory_equal _ _
      (endpoint_profile_partition_inventory size _ sameSize).symm)

end ReducibleFlow.Formal


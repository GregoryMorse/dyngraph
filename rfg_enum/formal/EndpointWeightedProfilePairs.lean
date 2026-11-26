module
public import EndpointSupportedProfileSplits
public import LogCiStrongProfileInvariance

@[expose] public section

/-! Complete class-weighted profile-pair coefficient, reindexed through
BOTH supported split/selection-vector maps. Arbitrary unsupported keys vanish. -/
namespace ReducibleFlow.Formal

noncomputable def endpointProfilePairWeight {size : Nat} (split : SccSourceSplitProfile size)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  (Binomial size split.fst.val *
    (arithmeticCycleClassWeight (cyclePartitionNumericProfile split.fst.val split.snd.snd) *
      arithmeticCycleClassWeight (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)) : Nat) *
    weight (cyclePartitionNumericProfile split.fst.val split.snd.snd)
      (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)

noncomputable def endpointProfilePairColumn (size : Nat) (key : List Nat)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  ((sccSourceSplitProfileListing size).elements.map (fun split =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile split.fst.val split.snd.snd) ++
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)) = key
    then endpointProfilePairWeight split weight else 0)).sum

theorem endpoint_supported_pair_weight {size : Nat} (output : CyclePartition size)
    (data : EndpointSupportedSplitProfile output) (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ a b c d, a.multiplicity = c.multiplicity → b.multiplicity = d.multiplicity → weight a b = weight c d) :
    endpointProfilePairWeight data.val weight =
      (Binomial (numericCycleProfileWeight (cyclePartitionNumericProfile size output))
        (numericCycleProfileWeight (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data))) *
        (arithmeticCycleClassWeight (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data)) *
          arithmeticCycleClassWeight (numericCycleRemainderProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data))) : Nat) *
      weight (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data))
        (numericCycleRemainderProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data)) := by
  have left : (numericCycleSelectedProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data)).multiplicity =
      (cyclePartitionNumericProfile data.val.fst.val data.val.snd.snd).multiplicity := endpoint_supported_split_selected_inventory output data
  have right : (numericCycleRemainderProfile (cyclePartitionNumericProfile size output) (endpointSupportedSplitVector output data)).multiplicity =
      (cyclePartitionNumericProfile (size - data.val.fst.val) data.val.snd.fst).multiplicity := endpoint_supported_split_remainder_inventory output data
  have mass := (numeric_cycle_profile_weight_invariant _ _ left).trans
    (cycle_partition_numeric_profile_weight data.val.fst.val data.val.snd.snd)
  have leftClass := log_ci_class_weight_inventory_invariant _ _ left
  have rightClass := log_ci_class_weight_inventory_invariant _ _ right
  have value := invariant _ _ _ _ left right
  unfold endpointProfilePairWeight
  rw [cycle_partition_numeric_profile_weight, mass, leftClass, rightClass, value]

theorem endpoint_supported_pair_normalized_sum {size : Nat} (output : CyclePartition size)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ a b c d, a.multiplicity = c.multiplicity → b.multiplicity = d.multiplicity → weight a b = weight c d) :
    ((endpointSupportedSplitProfileListing size output).elements.map (fun data => endpointProfilePairWeight data.val weight)).sum =
      endpointNormalizedSelectionSum (cyclePartitionNumericProfile size output) weight :=
  weighted_sum_relabel_integer _ _ (endpointSupportedSplitLabels output) _ _
    (fun data => endpoint_supported_pair_weight output data weight invariant)

theorem endpoint_profile_pair_supported_column {size : Nat} (output : CyclePartition size)
    (weight : NumericCycleProfile → NumericCycleProfile → Int)
    (invariant : ∀ a b c d, a.multiplicity = c.multiplicity → b.multiplicity = d.multiplicity → weight a b = weight c d) :
    endpointProfilePairColumn size (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output)) weight =
      endpointNormalizedSelectionSum (cyclePartitionNumericProfile size output) weight := by
  classical
  have selected := weighted_subtype_sum_integer (sccSourceSplitProfileListing size)
    (fun split => (numericCycleProfileSum (cyclePartitionNumericProfile split.fst.val split.snd.snd)
      (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)).multiplicity = output.val)
    (fun split => endpointProfilePairWeight split weight)
  refine (?_ : endpointProfilePairColumn size _ weight =
    ((endpointSupportedSplitProfileListing size output).elements.map (fun data => endpointProfilePairWeight data.val weight)).sum).trans
      (endpoint_supported_pair_normalized_sum output weight invariant)
  unfold endpointSupportedSplitProfileListing
  rw [selected]

  unfold endpointProfilePairColumn
  apply congrArg List.sum
  apply List.map_congr_left
  intro split _
  simp only [ggf_source_profile_column_iff]
  rfl

theorem endpoint_profile_pair_unsupported_zero (size : Nat) (key : List Nat)
    (absent : ∀ output : CyclePartition size, unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output) ≠ key)
    (weight : NumericCycleProfile → NumericCycleProfile → Int) : endpointProfilePairColumn size key weight = 0 := by
  classical
  unfold endpointProfilePairColumn
  have zero : (sccSourceSplitProfileListing size).elements.map (fun split =>
      if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile split.fst.val split.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (size - split.fst.val) split.snd.fst)) = key
      then endpointProfilePairWeight split weight else 0) =
      (sccSourceSplitProfileListing size).elements.map (fun _ => (0 : Int)) := by
    apply List.map_congr_left
    intro split _
    rw [endpoint_split_merged_source_column, ite_eq_right (absent (endpointMergedSplitPartition split))]
  rw [zero]
  exact sum_map_zero_integer _

end ReducibleFlow.Formal


module
public import PrimitiveLogCoefficientIsolation
public import GgfInverseSccModel

@[expose] public section

/-! Full raw profile/table correspondence, with both loop flags and
every supported or unsupported tuple key. No source evaluator is assumed. -/
namespace ReducibleFlow.Formal

noncomputable def rawStrongSingleOrbitProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun n partition => rawStrongSingleOrbitProfileCell loops (cyclePartitionNumericProfile n partition)

def primitiveLogProfileConvolution (input previous : GgfProfileSeries) (n : Nat) (key : List Nat) : Int :=
  IntPrefixSum (n + 1) (fun selected =>
    ((oeisArithmeticCyclePartitionListing (n - selected)).elements.map (fun complement =>
      ((oeisArithmeticCyclePartitionListing selected).elements.map (fun block =>
        if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile selected block) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - selected) complement)) = key then
          previous selected block * (Binomial (n - 1) (n - selected) : Int) * input (n - selected) complement
        else 0)).sum)).sum)

theorem primitive_log_whole_profile_table_export (input previous : GgfProfileSeries) (bound n : Nat)
    (bounded : n < bound) (key : List Nat) :
    primitiveLogSignedConvolution (ggfProfileLevels input bound) (ggfProfileLevels previous bound) n key =
      primitiveLogProfileConvolution input previous n key := by
  let inputs := ggfProfileLevels input bound
  let old := ggfProfileLevels previous bound
  let switched := fun selected =>
    ((inputs.getD (n - selected) []).map (fun added =>
      ((old.getD selected []).map (fun before =>
        if sortedMassList (added.fst ++ before.fst) = key then
          before.snd * (Binomial (n - 1) (n - selected) : Int) * added.snd else 0)).sum)).sum
  have reverse := standalone_cfg_prefix_reverse n switched
  have switchedProduct : primitiveLogSignedConvolution inputs old n key =
      IntPrefixSum (n + 1) (fun i => switched (n - i)) := by
    unfold primitiveLogSignedConvolution
    apply int_prefix_sum_congr
    intro i within
    have back : n - (n - i) = i := by omega
    unfold switched
    rw [back, sum_map_exchange_integer]
  refine switchedProduct.trans (reverse.trans ?_)
  unfold primitiveLogProfileConvolution
  apply int_prefix_sum_congr
  intro selected within
  have selectedBound : selected < bound := by omega
  have complementBound : n - selected < bound := by omega
  unfold switched inputs old
  rw [ggf_profile_levels_getter input bound (n - selected) complementBound,
    ggf_profile_levels_getter previous bound selected selectedBound]
  unfold ggfProfileTable
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro complement _
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  rw [ggf_source_sorted_concat_comm]

theorem raw_strong_whole_profile_convolution_export (loops : Bool) (n : Nat) (key : List Nat) :
    rawStrongProfileConvolution loops n key =
      primitiveLogProfileConvolution (sccSourceSignedProfileSeries loops)
        (rawStrongSingleOrbitProfileSeries loops) n key := by
  have expanded := weighted_sigma_sum_integer (finListing (n + 1))
    (fun selected => productListing (oeisArithmeticCyclePartitionListing (n - selected.val))
      (oeisArithmeticCyclePartitionListing selected.val))
    (fun profile : SccSourceSplitProfile n =>
      if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
          unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst)) = key then
        rawStrongAnchorProfileProductCell n loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
          (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst) else 0)
  refine expanded.trans ?_
  unfold primitiveLogProfileConvolution IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [weighted_product_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro complement _
  apply congrArg List.sum
  apply List.map_congr_left
  intro block _
  dsimp only
  split
  · unfold rawStrongAnchorProfileProductCell rawStrongSingleOrbitProfileSeries sccSourceSignedProfileSeries
    rw [cycle_partition_numeric_profile_weight, Int.mul_comm (Binomial _ _ : Int)]
  · rfl

theorem raw_strong_empty_profile_table (loops : Bool) :
    ggfProfileTable (rawStrongSingleOrbitProfileSeries loops) 0 = [([], 0)] := by
  have length : (oeisArithmeticCyclePartitionListing 0).elements.length = 1 := rfl
  have rows : (oeisArithmeticCyclePartitionListing 0).elements.map (fun partition =>
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile 0 partition),
        rawStrongSingleOrbitProfileCell loops (cyclePartitionNumericProfile 0 partition))) =
      (oeisArithmeticCyclePartitionListing 0).elements.map (fun _ => (([], 0) : List Nat × Int)) :=
    List.map_congr_left (fun partition _ => Prod.ext (ggf_actual_empty_profile_word partition)
      (raw_strong_single_orbit_empty_profile_cell loops _ (cycle_partition_numeric_profile_weight 0 partition)))
  unfold ggfProfileTable rawStrongSingleOrbitProfileSeries
  rw [rows, List.map_const', length]
  rfl

theorem raw_strong_actual_all_key_convolution (loops : Bool) (bound n : Nat) (positive : 0 < n)
    (bounded : n < bound) (key : List Nat) :
    primitiveLogSignedConvolution (ggfProfileLevels (sccSourceSignedProfileSeries loops) bound)
      (ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) bound) n key =
      weightedTableLookup ((ggfProfileLevels (sccSourceSignedProfileSeries loops) bound).getD n []) key := by
  classical
  rw [primitive_log_whole_profile_table_export _ _ bound n bounded key,
    ← raw_strong_whole_profile_convolution_export loops n key,
    ggf_profile_levels_getter (sccSourceSignedProfileSeries loops) bound n bounded]
  by_cases represented : ∃ output : CyclePartition n,
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) = key
  · obtain ⟨output, same⟩ := represented
    rw [← same, ggf_profile_table_whole_supported_getter]
    exact (raw_strong_actual_numeric_profile_identity loops n positive output).symm
  · have tableZero : weightedTableLookup (ggfProfileTable (sccSourceSignedProfileSeries loops) n) key = 0 := by
      unfold weightedTableLookup weightedTableObservation ggfProfileTable
      rw [List.map_map]
      have rows := congrArg List.sum (List.map_congr_left
        (l := (oeisArithmeticCyclePartitionListing n).elements) (fun partition _ =>
          show sccSourceSignedProfileSeries loops n partition *
            (if unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition) = key then (1 : Int) else 0) = 0 from by
            rw [ite_eq_right (fun same => represented ⟨partition, same⟩), Int.mul_zero]))
      exact rows.trans (sum_map_zero_integer _)
    rw [tableZero]
    unfold rawStrongProfileConvolution
    have term (profile : SccSourceSplitProfile n) :
        (if sortedMassList
            (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
              unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst)) = key then
          rawStrongAnchorProfileProductCell n loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
            (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst) else 0) = 0 := by
      have within : profile.fst.val ≤ n := by have h := profile.fst.isLt; omega
      have absent : ¬ sortedMassList
            (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
              unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - profile.fst.val) profile.snd.fst)) = key :=
          fun hit => represented ⟨ggfMergedCyclePartition n profile.fst.val within profile.snd.snd profile.snd.fst,
            (ggf_merged_profile_is_actual_partition n profile.fst.val within profile.snd.snd profile.snd.fst).symm.trans hit⟩
      exact ite_eq_right absent
    have rows := congrArg List.sum (List.map_congr_left
      (l := (sccSourceSplitProfileListing n).elements) (fun profile _ => term profile))
    exact rows.trans (sum_map_zero_integer _)

theorem raw_strong_actual_source_recurrence (loops : Bool) (bound n : Nat) (bounded : n + 1 < bound) (key : List Nat) :
    weightedTableLookup ((ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) bound).getD (n + 1) []) key =
      primitiveLogSourceCoefficient (ggfProfileLevels (sccSourceSignedProfileSeries loops) bound)
        (ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) bound) (n + 1) key := by
  have unit : (ggfProfileLevels (sccSourceSignedProfileSeries loops) bound).getD 0 [] = [([], 1)] := by
    rw [ggf_profile_levels_getter _ bound 0 (by omega), (ggf_actual_empty_profile_tables loops).1]
  have empty : (ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) bound).getD 0 [] = [([], 0)] := by
    rw [ggf_profile_levels_getter _ bound 0 (by omega), raw_strong_empty_profile_table loops]
  exact primitive_log_product_forces_source_recurrence _ _ n key unit empty
    (ggf_profile_levels_keys_sorted (rawStrongSingleOrbitProfileSeries loops) bound (n + 1) bounded)
    (raw_strong_actual_all_key_convolution loops bound (n + 1) (by omega) bounded key)

end ReducibleFlow.Formal


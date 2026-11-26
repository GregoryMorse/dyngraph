module
public import GgfInverseCoefficientIsolation
public import SccSourceProfileConvolution

@[expose] public section

/-! Actual signed SCC-discrete inverse count model, including every
supported and unsupported key, genuine empty rows, and the literal
terminating _inv_ggf native evaluator. -/
namespace ReducibleFlow.Formal

noncomputable def ggfMergedCyclePartition (n i : Nat) (within : i ≤ n)
    (left : CyclePartition i) (right : CyclePartition (n - i)) : CyclePartition n := by
  let sum := numericCycleProfileSum (cyclePartitionNumericProfile i left) (cyclePartitionNumericProfile (n - i) right)
  let bounded : NumericCycleProfile := {
    bound := n
    multiplicity := sum.multiplicity
    zero := sum.zero
    outside := fun length beyond => sum.outside length (by
      change max i (n - i) < length
      omega) }
  have weight := numeric_cycle_profile_sum_weight (cyclePartitionNumericProfile i left) (cyclePartitionNumericProfile (n - i) right)
  rw [cycle_partition_numeric_profile_weight, cycle_partition_numeric_profile_weight] at weight
  exact ⟨sum.multiplicity, bounded.zero, bounded.outside,
    (numeric_cycle_profile_weight_invariant bounded sum rfl).trans (weight.trans (by omega))⟩

theorem ggf_merged_profile_is_actual_partition (n i : Nat) (within : i ≤ n)
    (left : CyclePartition i) (right : CyclePartition (n - i)) :
    sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile i left) ++
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - i) right)) =
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n (ggfMergedCyclePartition n i within left right)) := by
  rw [ggf_source_sorted_profile_column]
  exact ggf_profile_word_inventory_equal _ _ rfl

theorem ggf_actual_scc_profile_product_positive_zero (loops : Bool) (n : Nat) (positive : 0 < n) (key : List Nat) :
    ggfProfileConvolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops) n key = 0 := by
  classical
  by_cases represented : ∃ partition : CyclePartition n,
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile n partition) = key
  · obtain ⟨partition, same⟩ := represented
    rw [← same, scc_source_complete_profile_inverse_unit_fin, ite_eq_right (by omega)]
  · unfold ggfProfileConvolution IntPrefixSum
    have zero : ∀ index : Fin (n + 1),
        ((oeisArithmeticCyclePartitionListing (n - index.val)).elements.map (fun right =>
          ((oeisArithmeticCyclePartitionListing index.val).elements.map (fun left =>
            if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
                unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key then
              (ggfUnrestrictedProfileSeries loops (n - index.val) right) * (Binomial n index.val : Int) *
                (sccSourceSignedProfileSeries loops index.val left) *
                (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left))
                  (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) : Nat) else 0)).sum)).sum = 0 := by
      intro index
      have within : index.val ≤ n := by have bound := index.isLt; omega
      have rows : ∀ right : CyclePartition (n - index.val),
          ((oeisArithmeticCyclePartitionListing index.val).elements.map (fun left =>
            if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
                unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key then
              (ggfUnrestrictedProfileSeries loops (n - index.val) right) * (Binomial n index.val : Int) *
                (sccSourceSignedProfileSeries loops index.val left) *
                (2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left))
                  (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) : Nat) else 0)).sum = 0 := by
        intro right
        refine (congrArg List.sum (List.map_congr_left
          (l := (oeisArithmeticCyclePartitionListing index.val).elements) (fun left _ => ?_))).trans
          (sum_map_zero_integer _)
        exact ite_eq_right (show ¬ sortedMassList
          (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
            unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key from
          fun hit => represented ⟨ggfMergedCyclePartition n index.val within left right,
            (ggf_merged_profile_is_actual_partition n index.val within left right).symm.trans hit⟩)
      exact (congrArg List.sum (List.map_congr_left (fun right _ => rows right))).trans (sum_map_zero_integer _)
    exact (congrArg List.sum (List.map_congr_left (fun index _ => zero index))).trans (sum_map_zero_integer _)

theorem ggf_actual_empty_profile_class (partition : CyclePartition 0) :
    arithmeticCycleClassWeight (cyclePartitionNumericProfile 0 partition) = 1 := by
  unfold arithmeticCycleClassWeight
  rw [cycle_partition_numeric_profile_weight]
  simp [numericCycleCentralizerFactor, cyclePartitionNumericProfile, partition.property.1, List.finRange_succ,
    List.finRange_zero, Factorial]

theorem ggf_actual_empty_profile_word (partition : CyclePartition 0) :
    unrestrictedCycleProfileWord (cyclePartitionNumericProfile 0 partition) = [] := by
  rw [ggf_profile_word_histogram]
  simp [cyclePartitionNumericProfile, partition.property.1, expandMassHistogram,
    List.finRange_succ, List.finRange_zero]

theorem ggf_actual_empty_profile_cells (loops : Bool) (partition : CyclePartition 0) :
    sccSourceProfileSignedCell loops (cyclePartitionNumericProfile 0 partition) = 1 ∧
      unrestrictedGraphCICell loops (cyclePartitionNumericProfile 0 partition) = 1 := by
  let profile := cyclePartitionNumericProfile 0 partition
  have empty : (numericCycleProfileVertexListing profile).elements.length = 0 :=
    (numeric_cycle_profile_vertex_weight profile).trans (cycle_partition_numeric_profile_weight 0 partition)
  have fixed := scc_source_empty_discrete_signed_count (numericCycleProfileVertexListing profile)
    (numericCycleProfilePermutation profile) loops empty
  refine ⟨?_, ?_⟩
  · unfold sccSourceProfileSignedCell sccSourceProfileFixedSigned
    rw [ggf_actual_empty_profile_class, fixed]
    rfl
  · unfold unrestrictedGraphCICell
    rw [ggf_actual_empty_profile_class, ggf_actual_empty_profile_word]
    cases loops <;> rfl

theorem ggf_actual_empty_profile_tables (loops : Bool) :
    ggfProfileTable (sccSourceSignedProfileSeries loops) 0 = [([], 1)] ∧
      ggfProfileTable (ggfUnrestrictedProfileSeries loops) 0 = [([], 1)] := by
  have length : (oeisArithmeticCyclePartitionListing 0).elements.length = 1 := rfl
  have first : (oeisArithmeticCyclePartitionListing 0).elements.map (fun partition =>
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile 0 partition),
        sccSourceProfileSignedCell loops (cyclePartitionNumericProfile 0 partition))) =
        (oeisArithmeticCyclePartitionListing 0).elements.map (fun _ => (([], 1) : List Nat × Int)) :=
    List.map_congr_left (fun partition _ => Prod.ext (ggf_actual_empty_profile_word partition)
      (ggf_actual_empty_profile_cells loops partition).1)
  have last : (oeisArithmeticCyclePartitionListing 0).elements.map (fun partition =>
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile 0 partition),
        (unrestrictedGraphCICell loops (cyclePartitionNumericProfile 0 partition) : Int))) =
        (oeisArithmeticCyclePartitionListing 0).elements.map (fun _ => (([], 1) : List Nat × Int)) :=
    List.map_congr_left (fun partition _ => Prod.ext (ggf_actual_empty_profile_word partition)
      (congrArg (fun x : Nat => (x : Int)) (ggf_actual_empty_profile_cells loops partition).2))
  constructor
  · unfold ggfProfileTable sccSourceSignedProfileSeries
    rw [first, List.map_const', length]
    rfl
  · unfold ggfProfileTable ggfUnrestrictedProfileSeries
    rw [last, List.map_const', length]
    rfl


theorem ggf_profile_levels_keys_sorted (series : GgfProfileSeries) (bound row : Nat) (bounded : row < bound)
    (entry : List Nat × Int) (member : entry ∈ (ggfProfileLevels series bound).getD row []) :
    sortedMassList entry.fst = entry.fst := by
  rw [ggf_profile_levels_getter series bound row bounded] at member
  obtain ⟨partition, _, same⟩ := List.mem_map.mp member
  cases same
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ first second => Nat.le_antisymm first second)
    (sorted_mass_list_ordered _) (ggf_profile_word_ordered _) (sorted_mass_list_permutation _)

theorem ggf_profile_levels_complete_convolution (left right : GgfProfileSeries) (leftBound rightBound row : Nat)
    (bounded : row < min leftBound rightBound) (key : List Nat) :
    ggfSignedConvolution (ggfProfileLevels left leftBound) (ggfProfileLevels right rightBound) row key =
      ggfProfileConvolution left right row key := by
  have first := ggf_source_multiply_native_getter (ggfProfileLevels left leftBound) (ggfProfileLevels right rightBound)
    row (by simpa only [ggf_profile_levels_length] using bounded) key
  have last := ggf_complete_profile_source_export left right leftBound rightBound row bounded key
  exact first.symm.trans last

theorem ggf_source_inverse_actual_scc_count (loops : Bool) (bound row : Nat) (bounded : row < bound + 1)
    (key : List Nat) :
    ggfDictionaryLookup ((ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).getD row []) key =
      weightedTableLookup ((ggfProfileLevels (sccSourceSignedProfileSeries loops) (bound + 1)).getD row []) key := by
  let blocks := ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)
  let model := ggfProfileLevels (sccSourceSignedProfileSeries loops) (bound + 1)
  have length : (ggfSourceInverse blocks).length = bound + 1 := by
    rw [ggf_source_inverse_length, ggf_profile_levels_length]
    omega
  have initial : ∀ key, weightedTableLookup (model.getD 0 []) key = weightedTableLookup [([], 1)] key := by
    intro key
    rw [ggf_profile_levels_getter (sccSourceSignedProfileSeries loops) (bound + 1) 0 (by omega),
      (ggf_actual_empty_profile_tables loops).1]
  have unit : blocks.getD 0 [] = [([], 1)] := by
    rw [ggf_profile_levels_getter (ggfUnrestrictedProfileSeries loops) (bound + 1) 0 (by omega),
      (ggf_actual_empty_profile_tables loops).2]
  have recurrence : ∀ n, n + 1 < (ggfSourceInverse blocks).length → ∀ key,
      weightedTableLookup (model.getD (n + 1) []) key = ggfSourceInverseCoefficient blocks model (n + 1) key := by
    intro n valid key
    have before : n + 1 < bound + 1 := by rw [length] at valid; exact valid
    have product : ggfSignedConvolution model blocks (n + 1) key = 0 :=
      (ggf_profile_levels_complete_convolution (sccSourceSignedProfileSeries loops) (ggfUnrestrictedProfileSeries loops)
        (bound + 1) (bound + 1) (n + 1) (by simpa using before) key).trans
          (ggf_actual_scc_profile_product_positive_zero loops (n + 1) (by omega) key)
    exact ggf_unit_product_forces_inverse_recurrence blocks model n key unit
      (ggf_profile_levels_keys_sorted (sccSourceSignedProfileSeries loops) (bound + 1) (n + 1) before) product
  exact ggf_source_inverse_whole_coefficient_unique blocks model initial recurrence row (by rw [length]; exact bounded) key

theorem ggf_profile_table_whole_supported_getter (series : GgfProfileSeries) (row : Nat) (partition : CyclePartition row) :
    weightedTableLookup (ggfProfileTable series row)
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition)) = series row partition := by
  classical
  unfold weightedTableLookup weightedTableObservation ggfProfileTable
  rw [List.map_map]
  have entry : ∀ other : CyclePartition row,
      series row other * (if unrestrictedCycleProfileWord (cyclePartitionNumericProfile row other) =
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition) then (1 : Int) else 0) =
        if other = partition then series row partition else 0 := by
    intro other
    by_cases same : other = partition
    · subst other
      rw [ite_eq_left rfl, ite_eq_left rfl, Int.mul_one]
    · have different : unrestrictedCycleProfileWord (cyclePartitionNumericProfile row other) ≠
          unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition) :=
        fun equal => same (unrestricted_cycle_partition_word_injective row other partition equal)
      rw [ite_eq_right different, ite_eq_right same, Int.mul_zero]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing row).elements) (fun other _ => entry other))
  exact changed.trans ((sum_map_single_integer (oeisArithmeticCyclePartitionListing row).nodup partition
    ((oeisArithmeticCyclePartitionListing row).complete partition) (series row partition)))

theorem ggf_source_inverse_actual_scc_profile_getter (loops : Bool) (bound row : Nat) (bounded : row < bound + 1)
    (partition : CyclePartition row) :
    ggfDictionaryLookup ((ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition)) =
      sccSourceProfileSignedCell loops (cyclePartitionNumericProfile row partition) := by
  rw [ggf_source_inverse_actual_scc_count loops bound row bounded,
    ggf_profile_levels_getter (sccSourceSignedProfileSeries loops) (bound + 1) row bounded,
    ggf_profile_table_whole_supported_getter]
  rfl

end ReducibleFlow.Formal


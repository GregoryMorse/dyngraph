module
public import PointedDiscreteProfileProducts

@[expose] public section

/-! Entire actual marked-discrete graph CLASS equals the genuine native
Point(S)*E coefficient, including row0. Full subset/permutation/class sums
are instantiated from actual graph counts; no evaluator callback assumed. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem pointed_discrete_ci_profile_convolution_actual_population (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops)
      vertices.elements.length (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      ((sccSourcePermutationCutListing vertices).elements.map (fun data =>
        @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
          (pointedStrongDiscretePermutationCutWeight vertices loops data) 0)).sum := by
  classical
  let key := unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)
  let value := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      pointedStrongDiscreteProfileProductFixed loops (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  let merged := fun profile : SccSourceSplitProfile vertices.elements.length =>
    if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key then
      pointedStrongDiscreteProfileProductCell vertices.elements.length loops
        (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
        (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst) else 0
  have contributions : ∀ profile, merged profile = value profile *
      (Binomial vertices.elements.length profile.fst.val *
        (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
          arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val)
            profile.snd.fst)) : Nat) := by
    intro profile
    unfold merged value
    split
    · unfold pointedStrongDiscreteProfileProductCell
      rw [cycle_partition_numeric_profile_weight]
      simp only [Int.natCast_mul, Int.mul_assoc, Int.mul_comm]
    · exact (Int.zero_mul _).symm
  have rows := congrArg List.sum (List.map_congr_left
    (l := (sccSourceSplitProfileListing vertices.elements.length).elements) (fun profile _ => contributions profile))
  have grouped := scc_source_whole_split_profile_sum vertices value
  refine (pointed_discrete_ci_profile_convolution_split_sum vertices loops key).trans (rows.trans (grouped.symm.trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro data _
  let profile := sccSourceSplitProfileTag vertices data
  have guard : sortedMassList
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) ++
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) = key ↔
      PermutationOrbitInventory vertices data.fst = output.val := by
    rw [ggf_source_profile_column_iff]
    exact (congrArg (fun inventory => inventory = output.val) (scc_source_split_profile_whole_inventory vertices data)) ▸ Iff.rfl
  unfold value
  by_cases hit : PermutationOrbitInventory vertices data.fst = output.val
  · rw [ite_eq_left hit, ite_eq_left (guard.mpr hit)]
    exact (pointed_strong_discrete_actual_split_signed_weight vertices loops data).symm
  · rw [ite_eq_right hit, ite_eq_right (fun equal => hit (guard.mp equal))]

theorem pointed_discrete_ci_profile_whole_permutation_sum (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((sccSourcePermutationCutListing vertices).elements.map (fun data =>
      @ite Int (PermutationOrbitInventory vertices data.fst = output.val) (Classical.propDecidable _)
        (pointedStrongDiscretePermutationCutWeight vertices loops data) 0)).sum =
      ((labelIsoListing vertices).elements.map (fun permutation =>
        @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
          (pointedSccDiscreteSignedCount vertices permutation loops) 0)).sum := by
  classical
  have expanded := weighted_sigma_sum_integer (labelIsoListing vertices)
    (invariantPredicateListing vertices)
    (fun data : SccSourcePermutationCut V =>
      if PermutationOrbitInventory vertices data.fst = output.val then pointedStrongDiscretePermutationCutWeight vertices loops data else 0)
  refine expanded.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro permutation _
  by_cases hit : PermutationOrbitInventory vertices permutation = output.val
  · simp only [hit, ite_true]
    exact (pointed_discrete_whole_strong_subset_convolution vertices permutation loops).symm
  · simp only [hit, ite_false]
    exact sum_map_zero_integer _

theorem pointed_discrete_whole_permutation_class_sum (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ((labelIsoListing vertices).elements.map (fun permutation =>
      @ite Int (PermutationOrbitInventory vertices permutation = output.val) (Classical.propDecidable _)
        (pointedSccDiscreteSignedCount vertices permutation loops) 0)).sum =
      pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile vertices.elements.length output) := by
  classical
  let profile := cyclePartitionNumericProfile vertices.elements.length output
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) output.val
  have filtered := weighted_subtype_sum_integer (labelIsoListing vertices)
    (fun permutation => PermutationOrbitInventory vertices permutation = output.val)
    (fun permutation => pointedSccDiscreteSignedCount vertices permutation loops)
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements)
    (fun permutation _ => pointed_discrete_profile_whole_fixed_signed_count vertices permutation.val loops profile permutation.property))
  refine filtered.symm.trans (rows.trans ?_)
  rw [finite_listing_constant_integer, cardinality_from_listing _ permutations]
  have count := permutation_inventory_weight_of_profile_size vertices profile
    (by rw [cycle_partition_numeric_profile_weight])
  change permutations.elements.length = arithmeticCycleClassWeight profile at count
  rw [count]
  exact Int.mul_comm _ _

theorem pointed_discrete_whole_profile_count_identity (vertices : FiniteListing V) (loops : Bool)
    (output : CyclePartition vertices.elements.length) :
    ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops)
      vertices.elements.length (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile vertices.elements.length output) :=
  (pointed_discrete_ci_profile_convolution_actual_population vertices loops output).trans
    ((pointed_discrete_ci_profile_whole_permutation_sum vertices loops output).trans
      (pointed_discrete_whole_permutation_class_sum vertices loops output))

theorem pointed_strong_inverse_ci_source_whole_profile_count (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile row output) := by
  rw [pointed_strong_inverse_ci_source_complete_actual_count loops bound row bounded]
  have transfer : ∀ (n : Nat), (finListing row).elements.length = n → ∀ part : CyclePartition n,
      ciProfileConvolution (actualPointedStrongCiProfileSeries loops) (sccSourceSignedProfileSeries loops) n
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n part)) =
          pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile n part) := by
    intro n same
    cases same
    intro part
    exact pointed_discrete_whole_profile_count_identity (finListing row) loops part
  exact transfer row (fin_listing_length row) output

theorem pointed_strong_inverse_ci_source_whole_literal_signed_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (bound : Nat) (bounded : vertices.elements.length < bound + 1)
    (output : CyclePartition vertices.elements.length) (inventory : PermutationOrbitInventory vertices permutation = output.val) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD vertices.elements.length [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length output) : Int) *
        pointedSccDiscreteSignedCount vertices permutation loops := by
  rw [pointed_strong_inverse_ci_source_whole_profile_count loops bound vertices.elements.length bounded output,
    pointed_discrete_profile_whole_fixed_signed_count vertices permutation loops
      (cyclePartitionNumericProfile vertices.elements.length output) inventory]
  rfl

theorem pointed_strong_inverse_ci_source_actual_negative_point_inverse (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      -ggfDictionaryLookup ((pointCiSource (strongPrimitiveSourceInput loops bound)).getD row [])
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) := by
  have inputUnique : (((strongPrimitiveSourceInput loops bound).getD row []).map Prod.fst).Nodup := by
    unfold strongPrimitiveSourceInput
    exact ggf_source_inverse_output_unique _ row (by rw [ggf_source_inverse_length, ggf_profile_levels_length]; omega)
  have point := point_ci_source_whole_getter (strongPrimitiveSourceInput loops bound) row
    (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) inputUnique
  rw [pointed_strong_inverse_ci_source_whole_profile_count loops bound row bounded output, point]
  change pointedDiscreteProfileSignedCell loops (cyclePartitionNumericProfile row output) =
    -(ggfDictionaryLookup ((ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) *
        ((unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)).count 1 : Int))
  rw [ggf_source_inverse_actual_scc_profile_getter loops bound row bounded output, unrestricted_profile_word_multiplicity]
  unfold pointedDiscreteProfileSignedCell pointedDiscreteProfileFixedSigned sccSourceProfileSignedCell
  simp only [Int.mul_neg, Int.neg_mul, Int.mul_assoc]

theorem ci_profile_convolution_whole_unsupported_zero (leftSeries rightSeries : GgfProfileSeries) (n : Nat) (key : List Nat)
    (unsupported : ∀ output : CyclePartition n, unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ≠ key) :
    ciProfileConvolution leftSeries rightSeries n key = 0 := by
  unfold ciProfileConvolution IntPrefixSum
  have zero : ∀ index : Fin (n + 1),
      ((oeisArithmeticCyclePartitionListing (n - index.val)).elements.map (fun right =>
        ((oeisArithmeticCyclePartitionListing index.val).elements.map (fun left =>
          if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
              unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key then
            (rightSeries (n - index.val) right) * (Binomial n index.val : Int) *
              (leftSeries index.val left) else 0)).sum)).sum = 0 := by
    intro index
    have within : index.val ≤ n := by have bound := index.isLt; omega
    have rows : ∀ right : CyclePartition (n - index.val),
        ((oeisArithmeticCyclePartitionListing index.val).elements.map (fun left =>
          if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
              unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key then
            (rightSeries (n - index.val) right) * (Binomial n index.val : Int) *
              (leftSeries index.val left) else 0)).sum = 0 := by
      intro right
      refine (congrArg List.sum (List.map_congr_left
        (l := (oeisArithmeticCyclePartitionListing index.val).elements) (fun left _ => ?_))).trans
        (sum_map_zero_integer _)
      exact ite_eq_right (show ¬ sortedMassList
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
          unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key from
        fun hit => unsupported (ggfMergedCyclePartition n index.val within left right)
          ((ggf_merged_profile_is_actual_partition n index.val within left right).symm.trans hit))
    exact (congrArg List.sum (List.map_congr_left (fun right _ => rows right))).trans (sum_map_zero_integer _)
  exact (congrArg List.sum (List.map_congr_left (fun index _ => zero index))).trans (sum_map_zero_integer _)

theorem pointed_strong_inverse_ci_source_whole_unsupported_zero (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat)
    (unsupported : ∀ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row []) key = 0 := by
  rw [pointed_strong_inverse_ci_source_complete_actual_count loops bound row bounded]
  exact ci_profile_convolution_whole_unsupported_zero _ _ row key unsupported

theorem pointed_strong_inverse_ci_source_every_key_negative_point_inverse (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row []) key =
      -ggfDictionaryLookup ((pointCiSource (strongPrimitiveSourceInput loops bound)).getD row []) key := by
  classical
  by_cases represented : ∃ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) = key
  · obtain ⟨output, same⟩ := represented
    rw [← same]
    exact pointed_strong_inverse_ci_source_actual_negative_point_inverse loops bound row bounded output
  · have unsupported : ∀ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key :=
      fun output same => represented ⟨output, same⟩
    rw [pointed_strong_inverse_ci_source_whole_unsupported_zero loops bound row bounded key unsupported]
    have inputUnique : (((strongPrimitiveSourceInput loops bound).getD row []).map Prod.fst).Nodup := by
      unfold strongPrimitiveSourceInput
      exact ggf_source_inverse_output_unique _ row (by rw [ggf_source_inverse_length, ggf_profile_levels_length]; omega)
    rw [point_ci_source_whole_getter (strongPrimitiveSourceInput loops bound) row key inputUnique]
    have sourceZero : ggfDictionaryLookup ((strongPrimitiveSourceInput loops bound).getD row []) key = 0 := by
      rw [strongPrimitiveSourceInput, ggf_source_inverse_actual_scc_count loops bound row bounded,
        ggf_profile_levels_getter (sccSourceSignedProfileSeries loops) (bound + 1) row bounded]
      exact ci_profile_table_whole_unsupported_zero _ row key unsupported
    rw [sourceZero, Int.zero_mul, Int.neg_zero]

end ReducibleFlow.Formal


module
public import FixedRootClassNormalization
public import ShiftCiActualInverseBridge
public import EndpointNativeTableModels

@[expose] public section

/-! The literal shifted inverse-E table equals the genuine class-weighted
fixed-root, unit-removed signed content at EVERY row and key. Initial zero,
unsupported keys, both loop flags and the actual nmax+1 slice are retained. -/
namespace ReducibleFlow.Formal

noncomputable def fixedRootShiftedContent (value : NumericCycleProfile → Int)
    (profile : NumericCycleProfile) : Int :=
  (profile.multiplicity 1 : Int) * value (numericCycleProfileRemoveUnit profile)

theorem fixed_root_shifted_content_inventory_invariant (value : NumericCycleProfile → Int)
    (invariant : ∀ a b, a.multiplicity = b.multiplicity → value a = value b)
    (first second : NumericCycleProfile) (same : first.multiplicity = second.multiplicity) :
    fixedRootShiftedContent value first = fixedRootShiftedContent value second := by
  unfold fixedRootShiftedContent
  rw [congrFun same 1, invariant (numericCycleProfileRemoveUnit first) (numericCycleProfileRemoveUnit second)
    (congrArg (fun inventory => removeOrbitInventory inventory 1) same)]

theorem fixed_root_shifted_content_class_coefficient (value : NumericCycleProfile → Int)
    (profile : NumericCycleProfile) (present : 0 < profile.multiplicity 1) :
    (arithmeticCycleClassWeight profile : Int) * fixedRootShiftedContent value profile =
      (numericCycleProfileWeight profile : Int) *
        ((arithmeticCycleClassWeight (numericCycleProfileRemoveUnit profile) : Int) *
          value (numericCycleProfileRemoveUnit profile)) := by
  unfold fixedRootShiftedContent
  rw [← Int.mul_assoc, fixed_root_whole_class_normalization_integer profile present, Int.mul_assoc]

theorem fixed_root_shifted_content_absent_zero (value : NumericCycleProfile → Int)
    (profile : NumericCycleProfile) (absent : profile.multiplicity 1 = 0) :
    fixedRootShiftedContent value profile = 0 := by
  rw [fixedRootShiftedContent, absent, Int.natCast_zero, Int.zero_mul]

theorem fixed_root_added_unit_profile_word (profile : NumericCycleProfile) :
    shiftCiSourceKey (unrestrictedCycleProfileWord profile) =
      unrestrictedCycleProfileWord (numericCycleProfileSum unitPoolNumericProfile profile) := by
  have unit : unrestrictedCycleProfileWord unitPoolNumericProfile = [1] := rfl
  have merged := ggf_source_sorted_profile_column unitPoolNumericProfile profile
  rw [unit, List.singleton_append] at merged
  exact merged

theorem fixed_root_removed_unit_profile_word (profile : NumericCycleProfile)
    (present : 0 < profile.multiplicity 1) :
    shiftCiSourceKey (unrestrictedCycleProfileWord (numericCycleProfileRemoveUnit profile)) =
      unrestrictedCycleProfileWord profile := by
  have recovered : (numericCycleProfileSum unitPoolNumericProfile (numericCycleProfileRemoveUnit profile)).multiplicity =
      profile.multiplicity := (singleton_orbit_inventory_add_iff profile.multiplicity _ 1).mpr ⟨present, rfl⟩
  exact (fixed_root_added_unit_profile_word (numericCycleProfileRemoveUnit profile)).trans
    (ggf_profile_word_inventory_equal _ _ recovered)

theorem degree_source_entire_fixed_root_signed_profile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    ((permutationFixedPointListing vertices permutation).elements.map (fun root =>
      ((degreeDiscreteEndpointGraphListing vertices permutation loops root.val).elements.map (fun graph =>
        AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property))).sum)).sum =
      -fixedRootShiftedContent (sccSourceProfileFixedSigned loops) profile := by
  have terms := congrArg List.sum (List.map_congr_left
    (l := (permutationFixedPointListing vertices permutation).elements) (fun root _ =>
      (degree_discrete_endpoint_whole_unmarked_signed_count vertices permutation loops root.val root.property).trans
        (congrArg Int.neg (scc_source_profile_fixed_signed_count _ _ loops (numericCycleProfileRemoveUnit profile)
          (numeric_unit_cycle_removal_complement_profile vertices permutation profile inventory root.val root.property)))))
  refine terms.trans ?_
  rw [finite_listing_constant_integer, cardinality_from_listing, permutation_fixed_point_inventory, congrFun inventory 1]
  unfold fixedRootShiftedContent
  change -(sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profile)) * (profile.multiplicity 1 : Int) =
    -((profile.multiplicity 1 : Int) * sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profile))
  rw [Int.neg_mul, Int.mul_comm]

theorem degree_sink_entire_fixed_root_signed_profile {V : Type} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (profile : NumericCycleProfile)
    (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    ((permutationFixedPointListing vertices permutation).elements.map (fun root =>
      ((degreeDiscreteSinkGraphListing vertices permutation loops root.val).elements.map (fun graph =>
        AlternatingSign (sccSourceGraphOrbitCount vertices permutation graph.val.val.val graph.val.property))).sum)).sum =
      -fixedRootShiftedContent (sccSourceProfileFixedSigned loops) profile := by
  have terms := congrArg List.sum (List.map_congr_left
    (l := (permutationFixedPointListing vertices permutation).elements) (fun root _ =>
      (degree_discrete_sink_whole_unmarked_signed_count vertices permutation loops root.val root.property).trans
        (congrArg Int.neg (scc_source_profile_fixed_signed_count _ _ loops (numericCycleProfileRemoveUnit profile)
          (numeric_unit_cycle_removal_complement_profile vertices permutation profile inventory root.val root.property)))))
  refine terms.trans ?_
  rw [finite_listing_constant_integer, cardinality_from_listing, permutation_fixed_point_inventory, congrFun inventory 1]
  unfold fixedRootShiftedContent
  change -(sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profile)) * (profile.multiplicity 1 : Int) =
    -((profile.multiplicity 1 : Int) * sccSourceProfileFixedSigned loops (numericCycleProfileRemoveUnit profile))
  rw [Int.neg_mul, Int.mul_comm]

theorem shift_ci_steps_lookup_complete_model (row : Nat) (mult : Int) (first second : GgfWordTable)
    (same : ∀ key, weightedTableLookup first key = weightedTableLookup second key) (key : List Nat) :
    weightedTableLookup (shiftCiSourceSteps row mult first) key =
      weightedTableLookup (shiftCiSourceSteps row mult second) key := by
  have observation := weighted_table_lookup_observation_ext first second same
    (fun word => if shiftCiSourceKey word = key then (1 : Int) else 0)
  have normalized : ∀ table : GgfWordTable,
      weightedTableLookup (shiftCiSourceSteps row mult table) key =
        (row : Int) * weightedTableObservation table
          (fun word => if shiftCiSourceKey word = key then (1 : Int) else 0) * mult := by
    intro table
    unfold weightedTableLookup weightedTableObservation shiftCiSourceSteps
    rw [List.map_map]
    have terms := congrArg List.sum (List.map_congr_left (l := table) (fun entry _ => show
      ((row : Int) * entry.snd * mult) * (if shiftCiSourceKey entry.fst = key then (1 : Int) else 0) =
        (row : Int) * (entry.snd * (if shiftCiSourceKey entry.fst = key then (1 : Int) else 0)) * mult from by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]))
    exact terms.trans (by rw [sum_map_mul_right_integer, sum_map_mul_left_integer])
  rw [normalized first, normalized second, observation]

theorem shift_ci_actual_inverse_weighted_reference (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    weightedTableLookup ((shiftCiActualSignedInverse loops bound 1).getD (row + 1) []) key =
      weightedTableLookup (shiftCiSourceSteps (row + 1) 1 (ggfProfileTable (sccSourceSignedProfileSeries loops) row)) key := by
  let blocks := ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)
  have before : row < (ggfSourceInverse blocks).length := by
    rw [ggf_source_inverse_length, ggf_profile_levels_length, Nat.max_eq_right (by omega)]
    exact bounded
  rw [shift_ci_actual_signed_inverse_complete_written_row loops bound 1 row bounded]
  apply shift_ci_steps_lookup_complete_model
  intro word
  rw [← ggf_dictionary_lookup_model _ word (ggf_source_inverse_output_unique blocks row before),
    ggf_source_inverse_actual_scc_count loops bound row bounded word,
    ggf_profile_levels_getter (sccSourceSignedProfileSeries loops) (bound + 1) row bounded]

theorem shift_ci_actual_inverse_fixed_root_supported (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (output : CyclePartition (row + 1)) :
    ggfDictionaryLookup ((shiftCiActualSignedInverse loops bound 1).getD (row + 1) [])
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (row + 1) output)) =
      endpointClassProfileSeries (fixedRootShiftedContent (sccSourceProfileFixedSigned loops)) (row + 1) output := by
  let profile := cyclePartitionNumericProfile (row + 1) output
  by_cases present : 0 < profile.multiplicity 1
  · let remaining := numericCycleProfileRemoveUnit profile
    have weight : numericCycleProfileWeight remaining = row := by
      rw [numeric_unit_cycle_removal_weight profile present, cycle_partition_numeric_profile_weight]
      omega
    let previous := endpointProfilePartition row remaining weight
    have inventory : (cyclePartitionNumericProfile row previous).multiplicity = remaining.multiplicity :=
      endpoint_profile_partition_inventory row remaining weight
    have word := (fixed_root_removed_unit_profile_word profile present).symm.trans
      (congrArg shiftCiSourceKey (ggf_profile_word_inventory_equal remaining (cyclePartitionNumericProfile row previous) inventory.symm))
    rw [word, shift_ci_actual_signed_inverse_profile_getter loops bound 1 row bounded previous, Int.mul_one]
    unfold endpointClassProfileSeries
    rw [fixed_root_shifted_content_class_coefficient _ profile present, cycle_partition_numeric_profile_weight]
    unfold sccSourceProfileSignedCell
    rw [log_ci_class_weight_inventory_invariant _ _ inventory,
      scc_source_profile_fixed_signed_inventory_invariant loops _ _ inventory]
  · have absent : profile.multiplicity 1 = 0 := by omega
    have noUnit : 1 ∉ unrestrictedCycleProfileWord profile := by
      have count := unrestricted_profile_word_multiplicity profile 1
      rw [absent] at count
      exact List.count_eq_zero.mp count
    rw [shift_ci_actual_signed_inverse_no_unit_zero loops bound 1 row bounded _ noUnit]
    unfold endpointClassProfileSeries
    rw [fixed_root_shifted_content_absent_zero _ profile absent, Int.mul_zero]

theorem shift_ci_actual_inverse_fixed_root_unsupported (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat)
    (unsupported : ∀ output : CyclePartition (row + 1),
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile (row + 1) output) ≠ key) :
    weightedTableLookup ((shiftCiActualSignedInverse loops bound 1).getD (row + 1) []) key = 0 := by
  classical
  rw [shift_ci_actual_inverse_weighted_reference loops bound row bounded key]
  apply ggf_dictionary_absent_weighted_zero
  intro member
  obtain ⟨entry, inside, hit⟩ := List.mem_map.mp member
  obtain ⟨original, inside, equal⟩ := List.mem_map.mp inside
  obtain ⟨previous, _, equalPrevious⟩ := List.mem_map.mp inside
  cases equalPrevious
  cases equal
  let profile := numericCycleProfileSum unitPoolNumericProfile (cyclePartitionNumericProfile row previous)
  have weight : numericCycleProfileWeight profile = row + 1 := by
    rw [numeric_cycle_profile_sum_weight, fixed_root_singleton_profile_weight, cycle_partition_numeric_profile_weight]
    omega
  let output := endpointProfilePartition (row + 1) profile weight
  have same : (cyclePartitionNumericProfile (row + 1) output).multiplicity = profile.multiplicity :=
    endpoint_profile_partition_inventory (row + 1) profile weight
  have column := (fixed_root_added_unit_profile_word (cyclePartitionNumericProfile row previous)).trans
    (ggf_profile_word_inventory_equal profile (cyclePartitionNumericProfile (row + 1) output) same.symm)
  exact unsupported output (column.symm.trans hit)

theorem shift_ci_actual_inverse_fixed_root_whole_row (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    weightedTableLookup ((shiftCiActualSignedInverse loops bound 1).getD (row + 1) []) key =
      weightedTableLookup (ggfProfileTable
        (endpointClassProfileSeries (fixedRootShiftedContent (sccSourceProfileFixedSigned loops))) (row + 1)) key := by
  classical
  by_cases represented : ∃ output : CyclePartition (row + 1),
      unrestrictedCycleProfileWord (cyclePartitionNumericProfile (row + 1) output) = key
  · obtain ⟨output, same⟩ := represented
    subst key
    have before : row < (ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))).length := by
      rw [ggf_source_inverse_length, ggf_profile_levels_length, Nat.max_eq_right (by omega)]
      exact bounded
    have unique : (((shiftCiActualSignedInverse loops bound 1).getD (row + 1) []).map Prod.fst).Nodup := by
      rw [shift_ci_actual_signed_inverse_complete_written_row loops bound 1 row bounded]
      exact shift_ci_steps_keys_unique _ _ _ (ggf_source_inverse_output_unique _ row before)
        (ggf_inverse_source_output_canonical _ row before)
    rw [← ggf_dictionary_lookup_model _ _ unique,
      shift_ci_actual_inverse_fixed_root_supported loops bound row bounded output,
      ggf_profile_table_whole_supported_getter]
  · have absent : ∀ output : CyclePartition (row + 1),
        unrestrictedCycleProfileWord (cyclePartitionNumericProfile (row + 1) output) ≠ key :=
      fun output same => represented ⟨output, same⟩
    rw [shift_ci_actual_inverse_fixed_root_unsupported loops bound row bounded key absent,
      ci_profile_table_whole_unsupported_zero _ _ key absent]

theorem shift_ci_actual_inverse_fixed_root_slice_models (loops : Bool) (bound : Nat) :
    EndpointNativeTableModels bound (shiftCiActualSignedInverseSlice loops bound 1)
      (fixedRootShiftedContent (sccSourceProfileFixedSigned loops)) := by
  refine ⟨shift_ci_actual_signed_inverse_slice_length loops bound 1, ?_⟩
  intro row bounded key
  rw [shift_ci_actual_signed_inverse_slice_read loops bound 1 row (by omega)]
  cases row with
  | zero =>
    rw [shift_ci_actual_signed_inverse_initial]
    unfold weightedTableLookup weightedTableObservation ggfProfileTable endpointClassProfileSeries
    rw [List.map_map]
    dsimp only [Function.comp_def]
    have terms : ∀ output : CyclePartition 0,
        ((arithmeticCycleClassWeight (cyclePartitionNumericProfile 0 output) : Int) *
          fixedRootShiftedContent (sccSourceProfileFixedSigned loops) (cyclePartitionNumericProfile 0 output)) *
          (if unrestrictedCycleProfileWord (cyclePartitionNumericProfile 0 output) = key then (1 : Int) else 0) = 0 := by
      intro output
      have absent : (cyclePartitionNumericProfile 0 output).multiplicity 1 = 0 := output.property.2.1 1 (by omega)
      rw [fixed_root_shifted_content_absent_zero _ _ absent, Int.mul_zero, Int.zero_mul]
    rw [congrArg List.sum (List.map_congr_left (l := (oeisArithmeticCyclePartitionListing 0).elements)
      (fun output _ => terms output)), sum_map_zero_integer]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.zero_mul, Int.add_zero]
  | succ row => exact shift_ci_actual_inverse_fixed_root_whole_row loops bound row (by omega) key

end ReducibleFlow.Formal


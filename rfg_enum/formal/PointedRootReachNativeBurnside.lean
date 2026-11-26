module
public import PointedRootReachBurnsideCounts

@[expose] public section

/-! The actual native table's FULL values sum is the whole Burnside
numerator. Exact factorial division counts all literal unlabeled rooted
graphs, all orders and both loops; no numerical integrality premise. -/
namespace ReducibleFlow.Formal
variable {V : Type}

noncomputable def entryReachClassProfileSeries (loops : Bool) : GgfProfileSeries :=
  fun n partition => pointedRootReachProfileClassCell loops (cyclePartitionNumericProfile n partition)

theorem entry_reach_complete_profile_burnside_sum (vertices : FiniteListing V) (loops : Bool) :
    ((oeisArithmeticCyclePartitionListing vertices.elements.length).elements.map
      (fun partition => entryReachClassProfileSeries loops vertices.elements.length partition)).sum =
      (entryReachBurnsideNumerator vertices loops : Int) := by
  classical
  let weight := fun permutation : LabelIso V V =>
    (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int)
  have grouped := supported_tag_grouping_integer (labelIsoListing vertices).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).elements
    (oeisArithmeticCyclePartitionListing vertices.elements.length).nodup (actualCyclePartition vertices)
    (fun permutation _ => (oeisArithmeticCyclePartitionListing vertices.elements.length).complete _)
    weight (fun _ => 1)
  simp only [Int.mul_one] at grouped
  have rows : ∀ partition : CyclePartition vertices.elements.length,
      (((labelIsoListing vertices).elements.map (fun permutation =>
        if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum) =
      entryReachClassProfileSeries loops vertices.elements.length partition := by
    intro partition
    have guard : ∀ permutation : LabelIso V V,
        actualCyclePartition vertices permutation = partition ↔ PermutationOrbitInventory vertices permutation = partition.val :=
      fun _ => ⟨congrArg Subtype.val, fun same => Subtype.ext same⟩
    have converted :
        ((labelIsoListing vertices).elements.map (fun permutation =>
          if actualCyclePartition vertices permutation = partition then weight permutation else 0)).sum =
        ((labelIsoListing vertices).elements.map (fun permutation =>
          if PermutationOrbitInventory vertices permutation = partition.val then weight permutation else 0)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro permutation _
      by_cases same : PermutationOrbitInventory vertices permutation = partition.val
      · rw [ite_eq_left same, ite_eq_left ((guard permutation).mpr same)]
      · rw [ite_eq_right same, ite_eq_right (fun hit => same ((guard permutation).mp hit))]
    exact converted.trans (pointed_root_reach_whole_permutation_class_sum vertices loops partition)
  have sums := congrArg List.sum (List.map_congr_left
    (l := (oeisArithmeticCyclePartitionListing vertices.elements.length).elements) (fun partition _ => rows partition))
  exact (grouped.trans sums).symm.trans (sum_map_nat_cast _ _)

theorem entry_reach_native_whole_class_profile_table (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (entryReachClassProfileSeries loops) row) key := by
  classical
  by_cases represented : ∃ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) = key
  · obtain ⟨output, same⟩ := represented
    rw [← same, pointed_root_reach_native_whole_profile_count loops bound row bounded output,
      ggf_profile_table_whole_supported_getter]
    rfl
  · have unsupported : ∀ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key :=
      fun output same => represented ⟨output, same⟩
    rw [pointed_root_reach_native_whole_unsupported_zero loops bound row bounded key unsupported,
      ci_profile_table_whole_unsupported_zero _ row key unsupported]

theorem entry_reach_native_whole_values_burnside_sum (vertices : FiniteListing V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    (((pointedRootReachGgfSource loops bound).getD vertices.elements.length []).map Prod.snd).sum =
      (entryReachBurnsideNumerator vertices loops : Int) := by
  let table := (pointedRootReachGgfSource loops bound).getD vertices.elements.length []
  have unique : (table.map Prod.fst).Nodup := by
    unfold table pointedRootReachGgfSource
    exact ggf_source_multiply_output_unique _ _ _ (by
      rw [ggf_profile_levels_length, pointed_strong_inverse_ci_source_length, Nat.min_self]
      exact bounded)
  have same : ∀ key, weightedTableLookup table key =
      weightedTableLookup (ggfProfileTable (entryReachClassProfileSeries loops) vertices.elements.length) key := by
    intro key
    rw [← ggf_dictionary_lookup_model _ key unique]
    exact entry_reach_native_whole_class_profile_table loops bound vertices.elements.length bounded key
  have observed := weighted_table_lookup_observation_ext table
    (ggfProfileTable (entryReachClassProfileSeries loops) vertices.elements.length) same (fun _ => 1)
  unfold weightedTableObservation ggfProfileTable at observed
  simp only [List.map_map, Function.comp_def, Int.mul_one] at observed
  exact observed.trans (entry_reach_complete_profile_burnside_sum vertices loops)

theorem entry_reach_native_whole_factorial_divisibility (vertices : FiniteListing V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    Factorial vertices.elements.length ∣
      ((((pointedRootReachGgfSource loops bound).getD vertices.elements.length []).map Prod.snd).sum).toNat := by
  rw [entry_reach_native_whole_values_burnside_sum vertices loops bound bounded, Int.toNat_natCast]
  exact entry_reach_whole_burnside_divisibility vertices loops

def entryReachNativeUnlabeledQuery (loops : Bool) (bound row : Nat) : Nat :=
  ((((pointedRootReachGgfSource loops bound).getD row []).map Prod.snd).sum).toNat / Factorial row

theorem entry_reach_native_whole_unlabeled_orbit_count (vertices : FiniteListing V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    entryReachNativeUnlabeledQuery loops bound vertices.elements.length = entryReachOrbitCount vertices loops := by
  unfold entryReachNativeUnlabeledQuery
  rw [entry_reach_native_whole_values_burnside_sum vertices loops bound bounded, Int.toNat_natCast]
  exact entry_reach_whole_burnside_average vertices loops

theorem entry_reach_native_whole_unlabeled_rooted_count (vertices : FiniteListing V) (h : V) (loops : Bool) (bound : Nat)
    (bounded : vertices.elements.length < bound + 1) :
    entryReachNativeUnlabeledQuery loops bound vertices.elements.length =
      (rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily loops E ∧ Flow E h)).elements.length :=
  (entry_reach_native_whole_unlabeled_orbit_count vertices loops bound bounded).trans
    (entry_reach_whole_rooted_orbit_count vertices h loops)

end ReducibleFlow.Formal


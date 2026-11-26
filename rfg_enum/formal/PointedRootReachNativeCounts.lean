module
public import PointedRootReachProfileCounts
public import GgfSourceConvolutionObservation

@[expose] public section

/-! ACTUAL source D X (Point(S)*E) outer product counts the whole literal
rooted-reach graph class. All callback models are discharged, both loops,
all orders, full permutations and every unsupported input key. -/
namespace ReducibleFlow.Formal

variable {V : Type}

theorem pointed_discrete_native_whole_profile_table (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pointedStrongInverseCiSource loops bound).getD row []) key =
      weightedTableLookup (ggfProfileTable (pointedDiscreteProfileSeries loops) row) key := by
  classical
  by_cases represented : ∃ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) = key
  · obtain ⟨output, same⟩ := represented
    rw [← same, pointed_strong_inverse_ci_source_whole_profile_count loops bound row bounded output,
      ggf_profile_table_whole_supported_getter]
    rfl
  · have unsupported : ∀ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key :=
      fun output same => represented ⟨output, same⟩
    rw [pointed_strong_inverse_ci_source_whole_unsupported_zero loops bound row bounded key unsupported,
      ci_profile_table_whole_unsupported_zero _ row key unsupported]

def pointedRootReachGgfSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceMultiply (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))
    (pointedStrongInverseCiSource loops bound)

theorem pointed_root_reach_ggf_source_length (loops : Bool) (bound : Nat) :
    (pointedRootReachGgfSource loops bound).length = bound + 1 := by
  unfold pointedRootReachGgfSource
  rw [ggf_source_multiply_length, ggf_profile_levels_length, pointed_strong_inverse_ci_source_length, Nat.min_self]

theorem pointed_root_reach_actual_native_outer_getter (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row []) key =
      ggfProfileConvolution (pointedDiscreteProfileSeries loops) (ggfUnrestrictedProfileSeries loops) row key := by
  unfold pointedRootReachGgfSource
  rw [ggf_source_multiply_native_getter _ _ row (by
    rw [ggf_profile_levels_length, pointed_strong_inverse_ci_source_length, Nat.min_self]
    exact bounded), ggf_signed_convolution_commutative]
  have same := ggf_source_convolution_complete_lookup_ext
    (pointedStrongInverseCiSource loops bound) (ggfProfileLevels (pointedDiscreteProfileSeries loops) (bound + 1))
    (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))
    (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1)) row
    (fun index within key => by
      rw [ggf_profile_levels_getter _ _ index (Nat.lt_of_le_of_lt within bounded)]
      have valid := Nat.lt_of_le_of_lt within bounded
      have unique : (((pointedStrongInverseCiSource loops bound).getD index []).map Prod.fst).Nodup := by
        unfold pointedStrongInverseCiSource
        exact ci_source_multiply_output_unique _ _ index (by
          rw [pointed_strong_ci_source_length, strong_primitive_source_input_length, Nat.min_self]
          exact valid)
      rw [← ggf_dictionary_lookup_model _ key unique]
      exact pointed_discrete_native_whole_profile_table loops bound index valid key)
    (fun _ _ _ => rfl) key
  have model := ggf_complete_profile_source_export (pointedDiscreteProfileSeries loops)
    (ggfUnrestrictedProfileSeries loops) (bound + 1) (bound + 1) row (by rw [Nat.min_self]; exact bounded) key
  exact same.trans ((ggf_source_multiply_native_getter _ _ row
    (by rw [ggf_profile_levels_length, ggf_profile_levels_length, Nat.min_self]; exact bounded) key).symm.trans model)

theorem pointed_root_reach_native_whole_profile_count (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      pointedRootReachProfileClassCell loops (cyclePartitionNumericProfile row output) := by
  rw [pointed_root_reach_actual_native_outer_getter loops bound row bounded]
  have transfer : ∀ (n : Nat), (finListing row).elements.length = n → ∀ part : CyclePartition n,
      ggfProfileConvolution (pointedDiscreteProfileSeries loops) (ggfUnrestrictedProfileSeries loops) n
        (unrestrictedCycleProfileWord (cyclePartitionNumericProfile n part)) =
          pointedRootReachProfileClassCell loops (cyclePartitionNumericProfile n part) := by
    intro n same
    cases same
    intro part
    exact pointed_root_reach_whole_profile_count_identity (finListing row) loops part
  exact transfer row (fin_listing_length row) output

theorem pointed_root_reach_native_whole_literal_graph_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (loops : Bool) (bound : Nat) (bounded : vertices.elements.length < bound + 1)
    (output : CyclePartition vertices.elements.length) (inventory : PermutationOrbitInventory vertices permutation = output.val) :
    ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD vertices.elements.length [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length output) : Int) *
        (finiteCardinality ⟨pointedRootReachFixedGraphListing vertices permutation loops⟩ : Int) := by
  rw [pointed_root_reach_native_whole_profile_count loops bound vertices.elements.length bounded output,
    pointed_root_reach_whole_profile_count_model vertices permutation loops
      (cyclePartitionNumericProfile vertices.elements.length output) inventory]
  rfl

theorem ggf_profile_convolution_whole_unsupported_zero (leftSeries rightSeries : GgfProfileSeries) (n : Nat) (key : List Nat)
    (unsupported : ∀ output : CyclePartition n, unrestrictedCycleProfileWord (cyclePartitionNumericProfile n output) ≠ key) :
    ggfProfileConvolution leftSeries rightSeries n key = 0 := by
  unfold ggfProfileConvolution IntPrefixSum
  have zero : ∀ index : Fin (n + 1),
      ((oeisArithmeticCyclePartitionListing (n - index.val)).elements.map (fun right =>
        ((oeisArithmeticCyclePartitionListing index.val).elements.map (fun left =>
          if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
              unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key then
            (rightSeries (n - index.val) right) * (Binomial n index.val : Int) *
              (leftSeries index.val left) * (2 ^ unrestrictedCycleCross
              (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left))
              (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) : Nat) else 0)).sum)).sum = 0 := by
    intro index
    have within : index.val ≤ n := by have bound := index.isLt; omega
    have rows : ∀ right : CyclePartition (n - index.val),
        ((oeisArithmeticCyclePartitionListing index.val).elements.map (fun left =>
          if sortedMassList (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left) ++
              unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) = key then
            (rightSeries (n - index.val) right) * (Binomial n index.val : Int) *
              (leftSeries index.val left) * (2 ^ unrestrictedCycleCross
              (unrestrictedCycleProfileWord (cyclePartitionNumericProfile index.val left))
              (unrestrictedCycleProfileWord (cyclePartitionNumericProfile (n - index.val) right)) : Nat) else 0)).sum = 0 := by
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

theorem pointed_root_reach_native_whole_unsupported_zero (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat)
    (unsupported : ∀ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) ≠ key) :
    ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row []) key = 0 := by
  rw [pointed_root_reach_actual_native_outer_getter loops bound row bounded]
  exact ggf_profile_convolution_whole_unsupported_zero _ _ row key unsupported

theorem pointed_root_reach_native_whole_natural_count (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    (ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output))).toNat =
      arithmeticCycleClassWeight (cyclePartitionNumericProfile row output) *
        actualPointedRootReachProfileCount loops (cyclePartitionNumericProfile row output) := by
  rw [pointed_root_reach_native_whole_profile_count loops bound row bounded output]
  unfold pointedRootReachProfileClassCell
  rw [← Int.natCast_mul, Int.toNat_natCast]

theorem pointed_root_reach_native_every_key_nonnegative (loops : Bool) (bound row : Nat)
    (bounded : row < bound + 1) (key : List Nat) :
    0 ≤ ggfDictionaryLookup ((pointedRootReachGgfSource loops bound).getD row []) key := by
  classical
  by_cases represented : ∃ output : CyclePartition row, unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output) = key
  · obtain ⟨output, same⟩ := represented
    rw [← same, pointed_root_reach_native_whole_profile_count loops bound row bounded output]
    unfold pointedRootReachProfileClassCell
    rw [← Int.natCast_mul]
    exact Int.natCast_nonneg _
  · rw [pointed_root_reach_native_whole_unsupported_zero loops bound row bounded key
      (fun output same => represented ⟨output, same⟩)]
    exact Int.le_refl _

end ReducibleFlow.Formal


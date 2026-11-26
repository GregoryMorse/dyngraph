module
public import PrimitiveLogSourceUniqueness
public import PrimitiveLogProfileConvolution

@[expose] public section

/-! Actual complete native primitive-log counts on the genuine native
Strong SET inverse input. No source counting callback is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def strongPrimitiveSourceInput (loops : Bool) (bound : Nat) : List GgfWordTable :=
  ggfSourceInverse (ggfProfileLevels (ggfUnrestrictedProfileSeries loops) (bound + 1))

def strongPrimitiveSource (loops : Bool) (bound : Nat) : List GgfWordTable :=
  primitiveLogSource (strongPrimitiveSourceInput loops bound)

theorem strong_primitive_source_input_length (loops : Bool) (bound : Nat) :
    (strongPrimitiveSourceInput loops bound).length = bound + 1 := by
  rw [strongPrimitiveSourceInput, ggf_source_inverse_length, ggf_profile_levels_length]
  omega

theorem strong_primitive_source_length (loops : Bool) (bound : Nat) :
    (strongPrimitiveSource loops bound).length = bound + 1 := by
  rw [strongPrimitiveSource, primitive_log_source_length, strong_primitive_source_input_length]
  omega

theorem strong_primitive_source_whole_count (loops : Bool) (bound row : Nat) (bounded : row < bound + 1)
    (key : List Nat) :
    ggfDictionaryLookup ((strongPrimitiveSource loops bound).getD row []) key =
      weightedTableLookup ((ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) (bound + 1)).getD row []) key := by
  let input := strongPrimitiveSourceInput loops bound
  let reference := ggfProfileLevels (sccSourceSignedProfileSeries loops) (bound + 1)
  let model := ggfProfileLevels (rawStrongSingleOrbitProfileSeries loops) (bound + 1)
  have inputUnique : ∀ n, n < input.length → ((input.getD n []).map Prod.fst).Nodup :=
    fun n within => ggf_source_inverse_output_unique _ n within
  have inputSame : ∀ n, n < input.length → ∀ word,
      weightedTableLookup (input.getD n []) word = weightedTableLookup (reference.getD n []) word := by
    intro n within word
    have valid : n < bound + 1 := by change n < (strongPrimitiveSourceInput loops bound).length at within; rw [strong_primitive_source_input_length] at within; exact within
    exact (ggf_dictionary_lookup_model _ word (inputUnique n within)).symm.trans
      (ggf_source_inverse_actual_scc_count loops bound n valid word)
  have initial : ∀ word, weightedTableLookup (model.getD 0 []) word = weightedTableLookup [([], 0)] word := by
    intro word
    rw [ggf_profile_levels_getter (rawStrongSingleOrbitProfileSeries loops) (bound + 1) 0 (by omega),
      raw_strong_empty_profile_table loops]
  have recurrence : ∀ n, n + 1 < (primitiveLogSource input).length → ∀ word,
      weightedTableLookup (model.getD (n + 1) []) word = primitiveLogSourceCoefficient reference model (n + 1) word := by
    intro n within word
    have valid : n + 1 < bound + 1 := by
      change n + 1 < (strongPrimitiveSource loops bound).length at within
      rw [strong_primitive_source_length] at within
      exact within
    exact raw_strong_actual_source_recurrence loops (bound + 1) n valid word
  exact primitive_log_source_whole_coefficient_unique input reference model inputUnique inputSame initial recurrence row
    (by change row < (strongPrimitiveSource loops bound).length; rw [strong_primitive_source_length]; exact bounded) key

theorem strong_primitive_source_profile_getter (loops : Bool) (bound row : Nat) (bounded : row < bound + 1)
    (partition : CyclePartition row) :
    ggfDictionaryLookup ((strongPrimitiveSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row partition)) =
      rawStrongSingleOrbitProfileCell loops (cyclePartitionNumericProfile row partition) := by
  rw [strong_primitive_source_whole_count loops bound row bounded,
    ggf_profile_levels_getter (rawStrongSingleOrbitProfileSeries loops) (bound + 1) row bounded,
    ggf_profile_table_whole_supported_getter]
  rfl

theorem strong_primitive_source_literal_graph_getter (vertices : FiniteListing V) (permutation : LabelIso V V)
    (anchor : V) (loops : Bool) (bound : Nat) (bounded : vertices.elements.length < bound + 1)
    (partition : CyclePartition vertices.elements.length)
    (inventory : PermutationOrbitInventory vertices permutation = partition.val) :
    ggfDictionaryLookup ((strongPrimitiveSource loops bound).getD vertices.elements.length [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length partition)) =
      -(arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length partition) : Int) *
        (finiteCardinality ⟨strongSetSingleOrbitGraphListing vertices permutation anchor loops⟩ : Nat) :=
  (strong_primitive_source_profile_getter loops bound vertices.elements.length bounded partition).trans
    (raw_strong_single_orbit_literal_profile_cell vertices permutation
      (cyclePartitionNumericProfile vertices.elements.length partition) inventory anchor loops)

theorem strong_primitive_source_output_unique (loops : Bool) (bound row : Nat) (bounded : row < bound + 1) :
    (((strongPrimitiveSource loops bound).getD row []).map Prod.fst).Nodup :=
  primitive_log_source_output_unique (strongPrimitiveSourceInput loops bound)
    (fun n within => ggf_source_inverse_output_unique _ n within) row
    (by change row < (strongPrimitiveSource loops bound).length; rw [strong_primitive_source_length]; exact bounded)

end ReducibleFlow.Formal


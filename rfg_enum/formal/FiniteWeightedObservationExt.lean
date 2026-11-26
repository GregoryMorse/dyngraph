module
public import FiniteWeightedTables
public import CoefficientSupport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {K : Type u}

/-- Any finite support containing the table's actual keys reconstructs
every observation from complete keyed coefficients, including signed ones. -/
theorem weighted_table_supported_observation [DecidableEq K] (table : FiniteWeightedTable K)
    (keys : List K) (nodup : keys.Nodup) (supported : ∀ entry, entry ∈ table → entry.fst ∈ keys)
    (observe : K → Int) :
    weightedTableObservation table observe =
      (keys.map (fun key => weightedTableLookup table key * observe key)).sum := by
  have grouped := supported_tag_grouping_integer table keys nodup Prod.fst supported Prod.snd observe
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  have coefficient : coefficientAt table key = weightedTableLookup table key :=
    coefficient_at_indicator_sum table key
  exact congrArg (fun value => value * observe key) coefficient

/-- Equality at every complete key implies equality of arbitrary finite
observations. No bound on the key type or finite-prefix hypothesis is used. -/
theorem weighted_table_lookup_observation_ext [DecidableEq K] (first second : FiniteWeightedTable K)
    (same : ∀ key, weightedTableLookup first key = weightedTableLookup second key)
    (observe : K → Int) :
    weightedTableObservation first observe = weightedTableObservation second observe := by
  let keys := uniqueTermKeys ((first ++ second).map Prod.fst)
  have firstSupport : ∀ entry, entry ∈ first → entry.fst ∈ keys := fun entry member =>
    (mem_unique_term_keys _).mpr (List.mem_map.mpr ⟨entry, List.mem_append_left _ member, rfl⟩)
  have secondSupport : ∀ entry, entry ∈ second → entry.fst ∈ keys := fun entry member =>
    (mem_unique_term_keys _).mpr (List.mem_map.mpr ⟨entry, List.mem_append_right _ member, rfl⟩)
  rw [weighted_table_supported_observation first keys (unique_term_keys_nodup _) firstSupport,
    weighted_table_supported_observation second keys (unique_term_keys_nodup _) secondSupport]
  exact congrArg List.sum (List.map_congr_left (fun key _ => congrArg (fun value => value * observe key) (same key)))

end ReducibleFlow.Formal


module
public import FiniteWeightedTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {K : Type u} {J : Type w}

/-- Signed scalar multiplication of a complete weighted table. -/
def weightedTableScale (coefficient : Int) (table : FiniteWeightedTable K) : FiniteWeightedTable K :=
  table.map (fun entry => (entry.fst, coefficient * entry.snd))

/-- Weighted finite substitution. Branch coefficients are multiplied,
and all equal output keys remain present until explicit coalescing. -/
def weightedTableBind (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) : FiniteWeightedTable J :=
  table.flatMap (fun entry => weightedTableScale entry.snd (branch entry.fst))

theorem weighted_table_observation_append (first second : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (first ++ second) observe =
      weightedTableObservation first observe + weightedTableObservation second observe := by
  simp only [weightedTableObservation, List.map_append, List.sum_append]

theorem weighted_table_scale_observation (coefficient : Int) (table : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (weightedTableScale coefficient table) observe =
      coefficient * weightedTableObservation table observe := by
  unfold weightedTableScale weightedTableObservation
  rw [List.map_map]
  simp only [Function.comp_def, Int.mul_assoc]
  exact sum_map_mul_left_integer table coefficient _

theorem weighted_table_bind_observation (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) (observe : J → Int) :
    weightedTableObservation (weightedTableBind table branch) observe =
      weightedTableObservation table (fun key => weightedTableObservation (branch key) observe) := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    change weightedTableObservation
      (weightedTableScale entry.snd (branch entry.fst) ++ weightedTableBind rest branch) observe =
      entry.snd * weightedTableObservation (branch entry.fst) observe +
        weightedTableObservation rest (fun key => weightedTableObservation (branch key) observe)
    rw [weighted_table_observation_append, weighted_table_scale_observation, ih]

theorem weighted_table_observation_congr (table : FiniteWeightedTable K)
    (first second : K → Int) (same : ∀ key, first key = second key) :
    weightedTableObservation table first = weightedTableObservation table second := by
  rw [funext same]

theorem weighted_table_bind_compact_branch [DecidableEq J] (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) (observe : J → Int) :
    weightedTableObservation (weightedTableBind table (fun key => weightedTableCompact (branch key))) observe =
      weightedTableObservation (weightedTableBind table branch) observe := by
  rw [weighted_table_bind_observation, weighted_table_bind_observation]
  exact weighted_table_observation_congr table _ _
    (fun key => weighted_table_compact_observation (branch key) observe)

theorem weighted_table_bind_compact_source [DecidableEq K] (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) (observe : J → Int) :
    weightedTableObservation (weightedTableBind (weightedTableCompact table) branch) observe =
      weightedTableObservation (weightedTableBind table branch) observe := by
  rw [weighted_table_bind_observation, weighted_table_compact_observation, weighted_table_bind_observation]

/-- A dictionary may coalesce at all three levels without changing any
output observation, even with signed cancellations or repeated keys. -/
theorem weighted_table_compact_bind_compact [DecidableEq K] [DecidableEq J]
    (table : FiniteWeightedTable K) (branch : K → FiniteWeightedTable J) (observe : J → Int) :
    weightedTableObservation
      (weightedTableCompact (weightedTableBind (weightedTableCompact table)
        (fun key => weightedTableCompact (branch key)))) observe =
      weightedTableObservation (weightedTableBind table branch) observe := by
  rw [weighted_table_compact_observation, weighted_table_bind_compact_branch,
    weighted_table_bind_compact_source]

theorem weighted_table_scale_lookup [DecidableEq K] (coefficient : Int)
    (table : FiniteWeightedTable K) (key : K) :
    weightedTableLookup (weightedTableScale coefficient table) key =
      coefficient * weightedTableLookup table key :=
  weighted_table_scale_observation coefficient table _

theorem weighted_table_bind_lookup [DecidableEq J] (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) (key : J) :
    weightedTableLookup (weightedTableBind table branch) key =
      weightedTableObservation table (fun source => weightedTableLookup (branch source) key) :=
  weighted_table_bind_observation table branch _

end ReducibleFlow.Formal



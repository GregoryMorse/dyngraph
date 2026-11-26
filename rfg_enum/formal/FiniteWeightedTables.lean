module
public import IntegerSums

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {K : Type u} {J : Type w}

abbrev FiniteWeightedTable (K : Type u) := List (K × Int)

def weightedTableObservation (table : FiniteWeightedTable K) (observe : K → Int) : Int :=
  (table.map (fun entry => entry.snd * observe entry.fst)).sum

def weightedTableLookup [DecidableEq K] (table : FiniteWeightedTable K) (key : K) : Int :=
  weightedTableObservation table (fun candidate => if candidate = key then 1 else 0)

/-- Update the first occurrence of a key, or insert a new key. Correctness
does not assume that an incoming table is already duplicate-free. -/
def weightedTableInsert [DecidableEq K] (added : K × Int) : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => [added]
  | entry :: rest =>
      if entry.fst = added.fst then (entry.fst, entry.snd + added.snd) :: rest
      else entry :: weightedTableInsert added rest

theorem weighted_table_insert_observation [DecidableEq K] (added : K × Int)
    (table : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (weightedTableInsert added table) observe =
      weightedTableObservation table observe + added.snd * observe added.fst := by
  induction table with
  | nil => simp [weightedTableInsert, weightedTableObservation]
  | cons entry rest ih =>
    rcases entry with ⟨key, weight⟩
    by_cases same : key = added.fst
    · simp [weightedTableInsert, same, weightedTableObservation, Int.add_mul,
        Int.add_assoc, Int.add_left_comm, Int.add_comm]
    · simp only [weightedTableInsert, same, if_false]
      change weight * observe key + weightedTableObservation (weightedTableInsert added rest) observe = _
      rw [ih]
      simp [weightedTableObservation, Int.add_assoc]

theorem weighted_table_insert_lookup [DecidableEq K] (added : K × Int)
    (table : FiniteWeightedTable K) (key : K) :
    weightedTableLookup (weightedTableInsert added table) key =
      weightedTableLookup table key + if added.fst = key then added.snd else 0 := by
  unfold weightedTableLookup
  rw [weighted_table_insert_observation]
  by_cases same : added.fst = key <;> simp [same]

def weightedTableCoalesce [DecidableEq K] : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => []
  | entry :: rest => weightedTableInsert entry (weightedTableCoalesce rest)

theorem weighted_table_coalesce_observation [DecidableEq K]
    (table : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (weightedTableCoalesce table) observe =
      weightedTableObservation table observe := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rw [weightedTableCoalesce, weighted_table_insert_observation, ih]
    simp [weightedTableObservation, Int.add_comm]

def weightedTableRemoveZeros : FiniteWeightedTable K → FiniteWeightedTable K
  | [] => []
  | entry :: rest =>
      if entry.snd = 0 then weightedTableRemoveZeros rest
      else entry :: weightedTableRemoveZeros rest

theorem weighted_table_remove_zeros_observation (table : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (weightedTableRemoveZeros table) observe =
      weightedTableObservation table observe := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    by_cases zero : entry.snd = 0
    · rw [weightedTableRemoveZeros, if_pos zero]
      change weightedTableObservation (weightedTableRemoveZeros rest) observe =
        entry.snd * observe entry.fst + weightedTableObservation rest observe
      rw [zero, Int.zero_mul, Int.zero_add]
      exact ih
    · rw [weightedTableRemoveZeros, if_neg zero]
      change entry.snd * observe entry.fst + weightedTableObservation (weightedTableRemoveZeros rest) observe =
        entry.snd * observe entry.fst + weightedTableObservation rest observe
      rw [ih]

def weightedTableCompact [DecidableEq K] (table : FiniteWeightedTable K) : FiniteWeightedTable K :=
  weightedTableRemoveZeros (weightedTableCoalesce table)

theorem weighted_table_compact_observation [DecidableEq K]
    (table : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (weightedTableCompact table) observe =
      weightedTableObservation table observe := by
  rw [weightedTableCompact, weighted_table_remove_zeros_observation, weighted_table_coalesce_observation]

theorem weighted_table_compact_lookup [DecidableEq K] (table : FiniteWeightedTable K) (key : K) :
    weightedTableLookup (weightedTableCompact table) key = weightedTableLookup table key :=
  weighted_table_compact_observation table _

def weightedTablePushforward (mapping : K → J) (table : FiniteWeightedTable K) : FiniteWeightedTable J :=
  table.map (fun entry => (mapping entry.fst, entry.snd))

theorem weighted_table_pushforward_observation (mapping : K → J)
    (table : FiniteWeightedTable K) (observe : J → Int) :
    weightedTableObservation (weightedTablePushforward mapping table) observe =
      weightedTableObservation table (fun key => observe (mapping key)) := by
  simp only [weightedTablePushforward, weightedTableObservation, List.map_map]
  rfl

/-- Coalescing remains exact under noninjective key maps: all preimages
add rather than overwriting one another. This includes Boolean-OR key shifts. -/
theorem weighted_table_compact_pushforward_lookup [DecidableEq J] (mapping : K → J)
    (table : FiniteWeightedTable K) (key : J) :
    weightedTableLookup (weightedTableCompact (weightedTablePushforward mapping table)) key =
      weightedTableObservation table (fun candidate => if mapping candidate = key then 1 else 0) := by
  rw [weighted_table_compact_lookup]
  exact weighted_table_pushforward_observation mapping table _

end ReducibleFlow.Formal


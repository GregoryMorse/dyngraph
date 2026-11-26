module
public import StandaloneLabeledCfgSparseDictionary
public import FiniteWeightedObservationExt

@[expose] public section

/-! Actual Counter += assignment, default zero, first insertion and
signed cancellations. The returned tuple removes zeros and sorts keys;
every finite signed observation and direct getter is preserved. -/
namespace ReducibleFlow.Formal

variable {K : Type} [DecidableEq K]

def standaloneValidHeaderCounterLoop (entries table : FiniteWeightedTable K) :
    FiniteWeightedTable K :=
  entries.foldl (fun out entry => standaloneCfgDictionaryWrite
    (entry.fst, standaloneCfgDictionaryRead out entry.fst + entry.snd) out) table

theorem standalone_valid_header_counter_loop_observation
    (entries table : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (standaloneValidHeaderCounterLoop entries table) observe =
      weightedTableObservation table observe + weightedTableObservation entries observe := by
  induction entries generalizing table with
  | nil => simp only [standaloneValidHeaderCounterLoop, List.foldl_nil, weightedTableObservation,
      List.map_nil, List.sum_nil, Int.add_zero]
  | cons head tail ih =>
    change weightedTableObservation (standaloneValidHeaderCounterLoop tail
      (standaloneCfgDictionaryWrite (head.fst, standaloneCfgDictionaryRead table head.fst + head.snd) table)) observe = _
    rw [ih, standalone_cfg_dictionary_assignment_as_increment, weighted_table_insert_observation]
    change weightedTableObservation table observe + head.snd * observe head.fst +
      weightedTableObservation tail observe = weightedTableObservation table observe +
        (head.snd * observe head.fst + weightedTableObservation tail observe)
    exact Int.add_assoc _ _ _

theorem standalone_valid_header_counter_loop_unique (entries table : FiniteWeightedTable K)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderCounterLoop entries table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons head tail ih => exact ih _ (standalone_cfg_dictionary_write_unique _ table unique)

def standaloneValidHeaderCounterFinish (less : K → K → Bool)
    (entries : FiniteWeightedTable K) : FiniteWeightedTable K :=
  ((standaloneValidHeaderCounterLoop entries []).filter (fun entry => decide (entry.snd ≠ 0))).mergeSort
    (fun a b => less a.fst b.fst)

theorem standalone_valid_header_counter_finish_observation (less : K → K → Bool)
    (entries : FiniteWeightedTable K) (observe : K → Int) :
    weightedTableObservation (standaloneValidHeaderCounterFinish less entries) observe =
      weightedTableObservation entries observe := by
  unfold standaloneValidHeaderCounterFinish
  have perm := (List.mergeSort_perm
    ((standaloneValidHeaderCounterLoop entries []).filter (fun entry => decide (entry.snd ≠ 0)))
      (fun a b => less a.fst b.fst)).map (fun entry => entry.snd * observe entry.fst)
  change _ = weightedTableObservation entries observe
  rw [weightedTableObservation, permutation_sum_integer perm, zero_coefficient_support_sum]
  change weightedTableObservation (standaloneValidHeaderCounterLoop entries []) observe = _
  rw [standalone_valid_header_counter_loop_observation]
  simp only [weightedTableObservation, List.map_nil, List.sum_nil, Int.zero_add]

theorem standalone_valid_header_counter_finish_unique (less : K → K → Bool)
    (entries : FiniteWeightedTable K) :
    ((standaloneValidHeaderCounterFinish less entries).map Prod.fst).Nodup := by
  have before := standalone_valid_header_counter_loop_unique entries [] List.nodup_nil
  have filtered : (((standaloneValidHeaderCounterLoop entries []).filter
      (fun entry => decide (entry.snd ≠ 0))).map Prod.fst).Nodup := by
    exact List.Pairwise.sublist ((List.filter_sublist).map Prod.fst) before
  exact ((List.mergeSort_perm _ _).map Prod.fst).symm.nodup filtered

theorem standalone_valid_header_counter_finish_nonzero (less : K → K → Bool)
    (entries : FiniteWeightedTable K) (entry : K × Int)
    (member : entry ∈ standaloneValidHeaderCounterFinish less entries) : entry.snd ≠ 0 := by
  have unsorted := (List.mergeSort_perm _ _).mem_iff.mp member
  exact of_decide_eq_true (List.mem_filter.mp unsorted).2

theorem standalone_valid_header_counter_finish_getter (less : K → K → Bool)
    (entries : FiniteWeightedTable K) (key : K) :
    standaloneCfgDictionaryRead (standaloneValidHeaderCounterFinish less entries) key =
      coefficientAt entries key := by
  rw [standalone_cfg_dictionary_read_whole_lookup _
    (standalone_valid_header_counter_finish_unique less entries), weightedTableLookup,
    standalone_valid_header_counter_finish_observation]
  exact (coefficient_at_indicator_sum entries key).symm

end ReducibleFlow.Formal


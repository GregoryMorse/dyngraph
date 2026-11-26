module
public import StandaloneValidHeaderFMMIsLastQueries
public import StandaloneLabeledCfgSparseDictionary

@[expose] public section

/-! Literal Is last-cone P2 item traversal and zero-suppressed add(q,w).
Whole graph observations and every dictionary key/default are bound. -/
namespace ReducibleFlow.Formal
open Classical

def standaloneValidHeaderFMMIsLastItem (mult w : Nat) (entry : Nat × Int) (table : FiniteWeightedTable Nat) :
    FiniteWeightedTable Nat :=
  standaloneValidHeaderFMMIsCoreAdd entry.1 ((mult : Int) * (w : Int) * entry.2) table

def standaloneValidHeaderFMMIsLastRows (mult w : Nat) : FiniteWeightedTable Nat → FiniteWeightedTable Nat → FiniteWeightedTable Nat
  | [], table => table
  | entry :: rest, table => standaloneValidHeaderFMMIsLastRows mult w rest (standaloneValidHeaderFMMIsLastItem mult w entry table)

theorem standalone_valid_header_fmm_Is_last_rows_observation (mult w : Nat)
    (entries table : FiniteWeightedTable Nat) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMIsLastRows mult w entries table) observe =
      weightedTableObservation table observe + (mult : Int) * (w : Int) * weightedTableObservation entries observe := by
  induction entries generalizing table with
  | nil => simp only [standaloneValidHeaderFMMIsLastRows,weightedTableObservation,List.map_nil,List.sum_nil,Int.mul_zero,Int.add_zero]
  | cons entry rest ih =>
    rw [standaloneValidHeaderFMMIsLastRows,ih]
    unfold standaloneValidHeaderFMMIsLastItem
    rw [standalone_valid_header_fmm_Is_core_add_observation]
    simp only [weightedTableObservation,List.map_cons,List.sum_cons,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem standalone_valid_header_fmm_Is_last_rows_unique (mult w : Nat) (entries table : FiniteWeightedTable Nat)
    (unique : (table.map Prod.fst).Nodup) :
    ((standaloneValidHeaderFMMIsLastRows mult w entries table).map Prod.fst).Nodup := by
  induction entries generalizing table with
  | nil => exact unique
  | cons entry rest ih =>
    exact ih _ (standalone_valid_header_fmm_Is_core_add_unique _ _ table unique)

def standaloneValidHeaderFMMIsLastRowsQuery {Other : Type} (kg : List (Nat × Nat)) (c lastConeSize mult : Nat)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSMSharedCache Other :=
  let prepared := standaloneValidHeaderFMMIsLastPreparedQuery kg c lastConeSize cache
  (standaloneValidHeaderFMMIsLastRows mult prepared.1 prepared.2.1 table,prepared.2.2)

theorem standalone_valid_header_fmm_Is_last_rows_query_WHOLE_graph_models
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k,g)]) c)
    (table : FiniteWeightedTable Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (observe : Nat → Int) :
    let mult := (flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 * FlatStrongNumber c
    weightedTableObservation (standaloneValidHeaderFMMIsLastRowsQuery (front ++ [(k,g)]) c (1 + k) mult table cache).1 observe =
      weightedTableObservation table observe +
        ((flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements.map
          (fun graph => observe (graphInDegree vertices graph.val.val.val r))).sum ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMIsLastRowsQuery (front ++ [(k,g)]) c (1 + k) mult table cache).2 := by
  have prepared := standalone_valid_header_fmm_Is_last_prepared_WHOLE_graph_models
    vertices h x r hx hr xr front k g c interior shape cache valid observe
  refine ⟨?_,prepared.2⟩
  change weightedTableObservation (standaloneValidHeaderFMMIsLastRows _ _ _ table) observe = _
  rw [standalone_valid_header_fmm_Is_last_rows_observation,prepared.1]
  simp only [Int.natCast_mul,Int.mul_assoc]

public theorem IsLastIndicatorSum {A : Type} (items : List A) (P : A → Prop) [DecidablePred P] :
    (items.map (fun a => if P a then (1 : Int) else 0)).sum = (selectionSize items P : Int) := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    by_cases selected : P a <;> simp [selectionSize,selected,ih,Int.add_comm]

public theorem IsLastDefaultRead (table : FiniteWeightedTable Nat) (q : Nat) :
    standaloneCfgDictionaryRead table q = (table.lookup q).getD 0 := by
  induction table with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key,weight⟩
    by_cases same : key = q
    · subst key; simp [standaloneCfgDictionaryRead]
    · simp only [standaloneCfgDictionaryRead,ite_eq_right same,List.lookup_cons,
        beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact ih

theorem standalone_valid_header_fmm_Is_last_rows_query_ALL_literal_q_default_getters
    {V Other : Type} (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (interior : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k,g)]) c)
    (table : FiniteWeightedTable Nat) (unique : (table.map Prod.fst).Nodup)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) (q : Nat) :
    let mult := (flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 * FlatStrongNumber c
    ((standaloneValidHeaderFMMIsLastRowsQuery (front ++ [(k,g)]) c (1 + k) mult table cache).1.lookup q).getD 0 =
      (table.lookup q).getD 0 +
        (selectionSize (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements
          (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int) := by
  let mult := (flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c)).getD 0 * FlatStrongNumber c
  have outputUnique := standalone_valid_header_fmm_Is_last_rows_unique mult
    (standaloneValidHeaderFMMIsLastPreparedQuery (front ++ [(k,g)]) c (1 + k) cache).1
    (standaloneValidHeaderFMMIsLastPreparedQuery (front ++ [(k,g)]) c (1 + k) cache).2.1 table unique
  have counts := (standalone_valid_header_fmm_Is_last_rows_query_WHOLE_graph_models
    vertices h x r hx hr xr front k g c interior shape table cache valid (fun d => if d = q then 1 else 0)).1
  have old := standalone_cfg_dictionary_read_whole_lookup table unique q
  have updated := standalone_cfg_dictionary_read_whole_lookup
    (standaloneValidHeaderFMMIsLastRowsQuery (front ++ [(k,g)]) c (1 + k) mult table cache).1 outputUnique q
  rw [IsLastDefaultRead] at old updated
  change ((standaloneValidHeaderFMMIsLastRowsQuery (front ++ [(k,g)]) c (1 + k) mult table cache).1.lookup q).getD 0 =
    (table.lookup q).getD 0 + (selectionSize (flatMarkedOriginalLastConeProfileGraphListing vertices h x r front k g c).elements
      (fun graph => graphInDegree vertices graph.val.val.val r = q) : Int)
  rw [old,updated]
  exact counts.trans (congrArg (fun value => weightedTableLookup table q + value) (IsLastIndicatorSum _ _))

theorem standalone_valid_header_fmm_Is_last_rows_query_foreign_lookup {Other : Type}
    (kg : List (Nat × Nat)) (c lastConeSize mult : Nat) (table : FiniteWeightedTable Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notS : key.1 ≠ "s") (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMIsLastRowsQuery kg c lastConeSize mult table cache).2.lookup key = cache.lookup key :=
  standalone_valid_header_fmm_Is_last_prepared_foreign_lookup kg c lastConeSize cache key notD notS notM notSM

end ReducibleFlow.Formal


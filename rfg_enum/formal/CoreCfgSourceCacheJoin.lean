module
public import PythonPointedInitiallyProgram
public import PointedRootReachEntryCache
public import OeisPairedEndpointExports
public import DegreeSourceSinkEntryCache

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal

/-- Mathematical projection of the literal `_monotone_cache`: recompute only
on absence or length <= request; otherwise return the entire stored series. -/
def coreCfgMonotoneSourceStep (body : Bool → Nat → List Int)
    (cache : Bool → Option (List Int)) (request : Nat) (loops : Bool) :
    List Int × (Bool → Option (List Int)) :=
  match cache loops with
  | none =>
    let values := body loops request
    (values, fun flag => if flag = loops then some values else cache flag)
  | some current =>
    if current.length ≤ request then
      let values := body loops request
      (values, fun flag => if flag = loops then some values else cache flag)
    else (current, cache)

theorem core_cfg_source_POINTED_entire_actual_BODY_monotone_step_IS_protected_native_cache
    (cache : PointedInitiallyCache) (request : Nat) (loops : Bool) :
    coreCfgMonotoneSourceStep pythonPointedInitiallyProgram cache request loops =
      pointedInitiallyCacheStep cache request loops := by
  unfold coreCfgMonotoneSourceStep pointedInitiallyCacheStep
  cases stored : cache loops <;>
    simp only [pointedInitiallyCacheWrite, python_pointed_initially_program_whole_table]

theorem core_cfg_source_PAIRED_entire_actual_BODY_monotone_step_IS_protected_native_cache
    (cache : DoublyPointedCache) (request : Nat) (loops : Bool) :
    coreCfgMonotoneSourceStep pythonDoublyPointedSource cache request loops =
      doublyPointedCacheStep cache request loops := by
  unfold coreCfgMonotoneSourceStep doublyPointedCacheStep
  cases cache loops <;> rfl

/-- The two independent outer longest-series dictionaries. Internal helper
LRU tables are outside this projection; no frame claim about them is made. -/
structure CoreCfgSourceCaches where
  pointed : PointedInitiallyCache
  paired : DoublyPointedCache

def coreCfgSourceCold : CoreCfgSourceCaches := ⟨fun _ => none, fun _ => none⟩

def CoreCfgSourceCachesModels (cache : CoreCfgSourceCaches) : Prop :=
  PointedInitiallyCacheModels cache.pointed ∧ DoublyPointedCacheModels cache.paired

/-- This caller actually executes the literal producer on a miss, and retains
both complete returned series and exact independent outer cache fields. -/
def coreCfgSourcePointedCall (cache : CoreCfgSourceCaches) (bound : Nat) (loops : Bool) :
    List Int × CoreCfgSourceCaches :=
  let result := coreCfgMonotoneSourceStep pythonPointedInitiallyProgram cache.pointed bound loops
  (result.fst, {cache with pointed := result.snd})

def coreCfgSourcePairedCall (cache : CoreCfgSourceCaches) (bound : Nat) (loops : Bool) :
    List Int × CoreCfgSourceCaches :=
  let result := coreCfgMonotoneSourceStep pythonDoublyPointedSource cache.paired bound loops
  (result.fst, {cache with paired := result.snd})

/-- Natural-count observation of the cyclic branch. The exact raw integer
return and the lossless bridge are proved below. The zero guard precedes
either cached producer; positive queries index the SAME returned list. -/
def coreCfgSourceCyclicQuery (cache : CoreCfgSourceCaches) (n : Nat)
    (singleSink loops : Bool) : Nat × CoreCfgSourceCaches :=
  if n = 0 then (1, cache) else
    let result := if singleSink then coreCfgSourcePairedCall cache n loops
      else coreCfgSourcePointedCall cache n loops
    ((result.fst.getD n 0).toNat, result.snd)

inductive CoreCfgSourceRequest where
  | pointed (bound : Nat) (loops : Bool)
  | paired (bound : Nat) (loops : Bool)
  | cyclic (n : Nat) (singleSink loops : Bool)

def coreCfgSourceStep (cache : CoreCfgSourceCaches) : CoreCfgSourceRequest → CoreCfgSourceCaches
  | .pointed n loops => (coreCfgSourcePointedCall cache n loops).snd
  | .paired n loops => (coreCfgSourcePairedCall cache n loops).snd
  | .cyclic n sink loops => (coreCfgSourceCyclicQuery cache n sink loops).snd

def coreCfgSourceHistory (requests : List CoreCfgSourceRequest) : CoreCfgSourceCaches :=
  requests.foldl coreCfgSourceStep coreCfgSourceCold

theorem core_cfg_source_COLD_has_BOTH_actual_empty_outer_memos :
    CoreCfgSourceCachesModels coreCfgSourceCold := by
  constructor <;> intro loops values impossible <;> cases impossible

theorem core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos
    (cache : CoreCfgSourceCaches) (models : CoreCfgSourceCachesModels cache)
    (bound : Nat) (loops : Bool) :
    PointedInitiallySeriesModels loops (coreCfgSourcePointedCall cache bound loops).fst ∧
      bound < (coreCfgSourcePointedCall cache bound loops).fst.length ∧
      CoreCfgSourceCachesModels (coreCfgSourcePointedCall cache bound loops).snd := by
  have result := pointed_initially_cache_step_complete cache.pointed models.1 bound loops
  unfold coreCfgSourcePointedCall
  rw [core_cfg_source_POINTED_entire_actual_BODY_monotone_step_IS_protected_native_cache]
  exact ⟨result.1, result.2.1, result.2.2, models.2⟩

theorem core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos
    (cache : CoreCfgSourceCaches) (models : CoreCfgSourceCachesModels cache)
    (bound : Nat) (loops : Bool) :
    DoublyPointedSeriesModels loops (coreCfgSourcePairedCall cache bound loops).fst ∧
      bound < (coreCfgSourcePairedCall cache bound loops).fst.length ∧
      CoreCfgSourceCachesModels (coreCfgSourcePairedCall cache bound loops).snd := by
  have result := doubly_pointed_cache_step_complete cache.paired models.2 bound loops
  unfold coreCfgSourcePairedCall
  rw [core_cfg_source_PAIRED_entire_actual_BODY_monotone_step_IS_protected_native_cache]
  exact ⟨result.1, result.2.1, models.1, result.2.2⟩

theorem core_cfg_source_CYCLIC_query_preserves_BOTH_outer_memos
    (cache : CoreCfgSourceCaches) (models : CoreCfgSourceCachesModels cache)
    (n : Nat) (singleSink loops : Bool) :
    CoreCfgSourceCachesModels (coreCfgSourceCyclicQuery cache n singleSink loops).snd := by
  unfold coreCfgSourceCyclicQuery
  split
  · exact models
  · cases singleSink with
    | false => exact (core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos cache models n loops).2.2
    | true => exact (core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos cache models n loops).2.2

theorem core_cfg_source_EVERY_mixed_actual_STEP_preserves_BOTH_outer_memos
    (cache : CoreCfgSourceCaches) (models : CoreCfgSourceCachesModels cache)
    (request : CoreCfgSourceRequest) : CoreCfgSourceCachesModels (coreCfgSourceStep cache request) := by
  cases request with
  | pointed n loops => exact (core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos cache models n loops).2.2
  | paired n loops => exact (core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos cache models n loops).2.2
  | cyclic n sink loops => exact core_cfg_source_CYCLIC_query_preserves_BOTH_outer_memos cache models n sink loops

theorem core_cfg_source_EVERY_COLD_mixed_history_DERIVES_BOTH_outer_memo_models
    (requests : List CoreCfgSourceRequest) : CoreCfgSourceCachesModels (coreCfgSourceHistory requests) := by
  have run : ∀ (items : List CoreCfgSourceRequest) (cache : CoreCfgSourceCaches),
      CoreCfgSourceCachesModels cache → CoreCfgSourceCachesModels (items.foldl coreCfgSourceStep cache) := by
    intro items
    induction items with
    | nil => intro cache models; exact models
    | cons request rest ih =>
      intro cache models
      exact ih _ (core_cfg_source_EVERY_mixed_actual_STEP_preserves_BOTH_outer_memos cache models request)
  exact run requests coreCfgSourceCold core_cfg_source_COLD_has_BOTH_actual_empty_outer_memos

/-- No cache/count/grammar premise: the actual source BODY + longest-series
cache + cyclic dispatcher gives the whole original physical counts at every
order, after EVERY actual mixed private/public outer-cache history. -/
theorem core_cfg_source_ENTIRE_actual_BODY_CACHE_CYCLIC_after_EVERY_COLD_mixed_history_COUNTS_original_GRAPH_families
    (requests : List CoreCfgSourceRequest) (n : Nat) (singleSink loops : Bool) :
    (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n singleSink loops).fst =
      (if n = 0 then 1 else if singleSink then OeisPairedEndpointEntryNumber loops n
        else entryReachOrbitCount (finListing n) loops) ∧
      CoreCfgSourceCachesModels (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n singleSink loops).snd := by
  have models := core_cfg_source_EVERY_COLD_mixed_history_DERIVES_BOTH_outer_memo_models requests
  refine ⟨?_, core_cfg_source_CYCLIC_query_preserves_BOTH_outer_memos _ models n singleSink loops⟩
  unfold coreCfgSourceCyclicQuery
  by_cases zero : n = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
  · rw [ite_eq_right zero, ite_eq_right zero]
    cases singleSink with
    | false =>
      have value := core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos _ models n loops
      exact congrArg Int.toNat (value.1 n value.2.1) |>.trans (Int.toNat_natCast _)
    | true =>
      have value := core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos _ models n loops
      exact congrArg Int.toNat (value.1 n value.2.1) |>.trans (Int.toNat_natCast _)

theorem core_cfg_source_ENTIRE_actual_CYCLIC_cached_value_IS_protected_CORE_selector_value
    (requests : List CoreCfgSourceRequest) (n : Nat) (singleSink loops : Bool) :
    (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n singleSink loops).fst =
      (if singleSink then oeisPairedEndpointCoreQuery n loops else oeisPointedRootReachCoreQuery n loops) := by
  rw [(core_cfg_source_ENTIRE_actual_BODY_CACHE_CYCLIC_after_EVERY_COLD_mixed_history_COUNTS_original_GRAPH_families requests n singleSink loops).1]
  by_cases zero : n = 0
  · subst n
    cases singleSink <;> rfl
  · rw [ite_eq_right zero]
    cases singleSink with
    | false =>
      change entryReachOrbitCount (finListing n) loops = oeisPointedRootReachCoreQuery n loops
      rw [oeisPointedRootReachCoreQuery, ite_eq_right zero,
        pointed_initially_native_whole_orbit_getter loops n n (Nat.lt_succ_self n), Int.toNat_natCast]
    | true => exact (oeis_paired_endpoint_whole_core_native_export loops n).symm

theorem core_cfg_source_ENTIRE_actual_CYCLIC_after_EVERY_mixed_history_IS_SAME_literal_CORE_dispatch
    (requests : List CoreCfgSourceRequest) (dagQuery : Nat → Bool → Nat)
    (n : Nat) (singleSink loops : Bool) :
    some (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n singleSink loops).fst =
      oeisNonisomorphicCfgSourceSelect dagQuery oeisPairedEndpointCoreQuery n singleSink false loops := by
  rw [core_cfg_source_ENTIRE_actual_CYCLIC_cached_value_IS_protected_CORE_selector_value]
  unfold oeisNonisomorphicCfgSourceSelect
  simp only [Bool.false_eq_true, ite_false]
  by_cases zero : n = 0
  · subst n
    cases singleSink <;> rfl
  · rw [ite_eq_right zero]

theorem core_cfg_source_ENTIRE_actual_BODY_CACHE_PUBLIC_after_EVERY_mixed_history_PRESERVES_ALL_THREE_assigned_interfaces
    (requests : List CoreCfgSourceRequest) (n : Nat) :
    (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n false true).fst = A396854EntryNumber n ∧
    (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n true false).fst = A398207EntryNumber n ∧
    (coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n true true).fst = A398256EntryNumber n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [core_cfg_source_ENTIRE_actual_CYCLIC_cached_value_IS_protected_CORE_selector_value]
    exact a396854_whole_native_export n
  · rw [core_cfg_source_ENTIRE_actual_CYCLIC_cached_value_IS_protected_CORE_selector_value]
    exact a398207_whole_native_export n
  · rw [core_cfg_source_ENTIRE_actual_CYCLIC_cached_value_IS_protected_CORE_selector_value]
    exact a398256_whole_native_export n

/-- Exact Python integer return of the cyclic source branch, with no
natural conversion in its evaluator. -/
def coreCfgSourceCyclicIntQuery (cache : CoreCfgSourceCaches) (n : Nat)
    (singleSink loops : Bool) : Int × CoreCfgSourceCaches :=
  if n = 0 then (1, cache) else
    let result := if singleSink then coreCfgSourcePairedCall cache n loops
      else coreCfgSourcePointedCall cache n loops
    (result.fst.getD n 0, result.snd)

theorem core_cfg_source_RAW_INTEGER_query_has_IDENTICAL_actual_returned_outer_caches
    (cache : CoreCfgSourceCaches) (n : Nat) (singleSink loops : Bool) :
    (coreCfgSourceCyclicIntQuery cache n singleSink loops).snd =
      (coreCfgSourceCyclicQuery cache n singleSink loops).snd := by
  unfold coreCfgSourceCyclicIntQuery coreCfgSourceCyclicQuery
  split <;> rfl

theorem core_cfg_source_ENTIRE_RAW_INTEGER_actual_BODY_CACHE_PUBLIC_after_EVERY_history_COUNTS_original_GRAPH_families
    (requests : List CoreCfgSourceRequest) (n : Nat) (singleSink loops : Bool) :
    (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n singleSink loops).fst =
      (if n = 0 then 1 else if singleSink then (OeisPairedEndpointEntryNumber loops n : Int)
        else (entryReachOrbitCount (finListing n) loops : Int)) := by
  have models := core_cfg_source_EVERY_COLD_mixed_history_DERIVES_BOTH_outer_memo_models requests
  unfold coreCfgSourceCyclicIntQuery
  by_cases zero : n = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
  · rw [ite_eq_right zero, ite_eq_right zero]
    cases singleSink with
    | false =>
      have value := core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos _ models n loops
      exact value.1 n value.2.1
    | true =>
      have value := core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos _ models n loops
      exact value.1 n value.2.1

theorem core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_EXACT_CAST_of_protected_NATURAL_count
    (requests : List CoreCfgSourceRequest) (n : Nat) (singleSink loops : Bool) :
    (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n singleSink loops).fst =
      ((coreCfgSourceCyclicQuery (coreCfgSourceHistory requests) n singleSink loops).fst : Int) := by
  rw [core_cfg_source_ENTIRE_RAW_INTEGER_actual_BODY_CACHE_PUBLIC_after_EVERY_history_COUNTS_original_GRAPH_families,
    (core_cfg_source_ENTIRE_actual_BODY_CACHE_CYCLIC_after_EVERY_COLD_mixed_history_COUNTS_original_GRAPH_families requests n singleSink loops).1]
  by_cases zero : n = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
    rfl
  · rw [ite_eq_right zero, ite_eq_right zero]
    cases singleSink <;> rfl

theorem core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_NONNEGATIVE_without_clamping
    (requests : List CoreCfgSourceRequest) (n : Nat) (singleSink loops : Bool) :
    0 ≤ (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n singleSink loops).fst := by
  rw [core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_EXACT_CAST_of_protected_NATURAL_count]
  exact Int.natCast_nonneg _

theorem core_cfg_source_ENTIRE_RAW_INTEGER_BODY_CACHE_PUBLIC_after_EVERY_history_JOINS_ALL_THREE_assigned_interfaces
    (requests : List CoreCfgSourceRequest) (n : Nat) :
    (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n false true).fst = (A396854EntryNumber n : Int) ∧
    (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n true false).fst = (A398207EntryNumber n : Int) ∧
    (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n true true).fst = (A398256EntryNumber n : Int) := by
  have counts := core_cfg_source_ENTIRE_actual_BODY_CACHE_PUBLIC_after_EVERY_mixed_history_PRESERVES_ALL_THREE_assigned_interfaces requests n
  refine ⟨?_, ?_, ?_⟩
  · rw [core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_EXACT_CAST_of_protected_NATURAL_count, counts.1]
  · rw [core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_EXACT_CAST_of_protected_NATURAL_count, counts.2.1]
  · rw [core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_EXACT_CAST_of_protected_NATURAL_count, counts.2.2]

theorem core_cfg_source_RAW_INTEGER_ZERO_guard_returns_ONE_before_ALL_cache_calls
    (cache : CoreCfgSourceCaches) (singleSink loops : Bool) :
    coreCfgSourceCyclicIntQuery cache 0 singleSink loops = (1, cache) := rfl

/-- The default getter is never used out of range on the actual public
positive source branch: its value is the literal strict Python list index. -/
theorem core_cfg_source_ENTIRE_RAW_INTEGER_POSITIVE_after_EVERY_history_HAS_exact_strict_SOURCE_INDEX
    (requests : List CoreCfgSourceRequest) (n : Nat) (positive : 0 < n)
    (singleSink loops : Bool) :
    ∃ (values : List Int) (next : CoreCfgSourceCaches) (within : n < values.length),
      (if singleSink then coreCfgSourcePairedCall (coreCfgSourceHistory requests) n loops
        else coreCfgSourcePointedCall (coreCfgSourceHistory requests) n loops) = (values, next) ∧
      coreCfgSourceCyclicIntQuery (coreCfgSourceHistory requests) n singleSink loops =
        (values[n]'within, next) := by
  have models := core_cfg_source_EVERY_COLD_mixed_history_DERIVES_BOTH_outer_memo_models requests
  let result := if singleSink then coreCfgSourcePairedCall (coreCfgSourceHistory requests) n loops
    else coreCfgSourcePointedCall (coreCfgSourceHistory requests) n loops
  have within : n < result.fst.length := by
    cases singleSink with
    | false => exact (core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos _ models n loops).2.1
    | true => exact (core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos _ models n loops).2.1
  refine ⟨result.fst, result.snd, within, rfl, ?_⟩
  rw [coreCfgSourceCyclicIntQuery, ite_eq_right (by omega : n ≠ 0)]
  change (result.fst.getD n 0, result.snd) = (result.fst[n], result.snd)
  rw [List.getElem_eq_getD]


abbrev CoreProducerAlgebraValue := List GgfWordTable × List GgfWordTable × List GgfWordTable

structure CoreProducerHelperCaches where
  parts : Nat → Option (List (List Nat))
  algebra : Nat → Bool → Option CoreProducerAlgebraValue

def coreProducerHelperCold : CoreProducerHelperCaches :=
  ⟨fun _ => none, fun _ _ => none⟩

def CoreProducerHelperModels (cache : CoreProducerHelperCaches) : Prop :=
  (∀ n values, cache.parts n = some values → values = pythonPartsSource n) ∧
    (∀ n loops value, cache.algebra n loops = some value → value = pythonDigraphAlgebraSource loops n)

def coreProducerPartsQuery (cache : CoreProducerHelperCaches) (n : Nat) :
    List (List Nat) × CoreProducerHelperCaches :=
  match cache.parts n with
  | some values => (values, cache)
  | none =>
    let values := pythonPartsSource n
    (values, {cache with parts := fun key => if key = n then some values else cache.parts key})

theorem core_producer_PARTS_actual_own_query_returns_ENTIRE_tuple_and_preserves_BOTH_helper_memos
    (cache : CoreProducerHelperCaches) (models : CoreProducerHelperModels cache) (n : Nat) :
    (coreProducerPartsQuery cache n).fst = pythonPartsSource n ∧
      CoreProducerHelperModels (coreProducerPartsQuery cache n).snd ∧
      (coreProducerPartsQuery cache n).snd.algebra = cache.algebra := by
  unfold coreProducerPartsQuery
  cases stored : cache.parts n with
  | some values => exact ⟨models.1 n values stored, models, rfl⟩
  | none =>
    refine ⟨rfl, ?_, rfl⟩
    constructor
    · intro key values found
      dsimp only at found
      by_cases same : key = n
      · subst key
        simp only [ite_true] at found
        exact (Option.some.inj found).symm
      · rw [ite_eq_right same] at found
        exact models.1 key values found
    · exact models.2

def coreProducerGraphLoop (loops : Bool) :
    List Nat → CoreProducerHelperCaches → List GgfWordTable → List GgfWordTable × CoreProducerHelperCaches
  | [], cache, out => (out, cache)
  | n :: rest, cache, out =>
    let parts := coreProducerPartsQuery cache n
    let level := parts.fst.map (fun word => (word, pythonGraphCiWordCell loops word))
    coreProducerGraphLoop loops rest parts.snd (out ++ [level])

def coreProducerGraphQuery (cache : CoreProducerHelperCaches) (bound : Nat) (loops : Bool) :
    List GgfWordTable × CoreProducerHelperCaches :=
  coreProducerGraphLoop loops (List.range (bound + 1)) cache []

theorem core_producer_GRAPH_actual_complete_parts_LOOP_preserves_ALL_values_and_helper_memos
    (loops : Bool) (rows : List Nat) (cache : CoreProducerHelperCaches)
    (models : CoreProducerHelperModels cache) (out : List GgfWordTable) :
    (coreProducerGraphLoop loops rows cache out).fst = out ++ rows.map (pythonGraphCiSourceLevel loops) ∧
      CoreProducerHelperModels (coreProducerGraphLoop loops rows cache out).snd ∧
      (coreProducerGraphLoop loops rows cache out).snd.algebra = cache.algebra := by
  induction rows generalizing cache out with
  | nil => exact ⟨(List.append_nil out).symm, models, rfl⟩
  | cons n rest ih =>
    have parts := core_producer_PARTS_actual_own_query_returns_ENTIRE_tuple_and_preserves_BOTH_helper_memos cache models n
    have later := ih (coreProducerPartsQuery cache n).snd parts.2.1
      (out ++ [(coreProducerPartsQuery cache n).fst.map (fun word => (word, pythonGraphCiWordCell loops word))])
    refine ⟨?_, later.2.1, later.2.2.trans parts.2.2⟩
    change (coreProducerGraphLoop loops rest (coreProducerPartsQuery cache n).snd _).fst = _
    rw [later.1, parts.1, List.map_cons, List.append_assoc]
    rfl

theorem core_producer_GRAPH_actual_all_natural_levels_IS_same_WHOLE_source_table
    (cache : CoreProducerHelperCaches) (models : CoreProducerHelperModels cache) (bound : Nat) (loops : Bool) :
    (coreProducerGraphQuery cache bound loops).fst = pythonGraphCiSource loops bound ∧
      CoreProducerHelperModels (coreProducerGraphQuery cache bound loops).snd ∧
      (coreProducerGraphQuery cache bound loops).snd.algebra = cache.algebra := by
  have run := core_producer_GRAPH_actual_complete_parts_LOOP_preserves_ALL_values_and_helper_memos
    loops (List.range (bound + 1)) cache models []
  refine ⟨?_, run.2⟩
  rw [coreProducerGraphQuery, run.1, List.nil_append]
  unfold pythonGraphCiSource
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro i before after
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]

def coreProducerAlgebraQuery (cache : CoreProducerHelperCaches) (n : Nat) (loops : Bool) :
    CoreProducerAlgebraValue × CoreProducerHelperCaches :=
  match cache.algebra n loops with
  | some value => (value, cache)
  | none =>
    let graphs := coreProducerGraphQuery cache n loops
    let D := graphs.fst
    let E := ggfSourceInverse D
    let S := negCiSource (logCiSource E)
    let value := (D, E, S)
    (value, {graphs.snd with algebra := fun bound flag =>
      if bound = n ∧ flag = loops then some value else graphs.snd.algebra bound flag})

theorem core_producer_ALGEBRA_actual_own_HIT_skips_GRAPH_and_ALL_PARTS_calls
    (cache : CoreProducerHelperCaches) (n : Nat) (loops : Bool) (value : CoreProducerAlgebraValue)
    (stored : cache.algebra n loops = some value) :
    coreProducerAlgebraQuery cache n loops = (value, cache) := by
  rw [coreProducerAlgebraQuery, stored]

theorem core_producer_ALGEBRA_actual_cached_D_E_S_retains_ENTIRE_source_values_and_nested_PARTS_effects
    (cache : CoreProducerHelperCaches) (models : CoreProducerHelperModels cache) (n : Nat) (loops : Bool) :
    (coreProducerAlgebraQuery cache n loops).fst = pythonDigraphAlgebraSource loops n ∧
      CoreProducerHelperModels (coreProducerAlgebraQuery cache n loops).snd := by
  cases stored : cache.algebra n loops with
  | some value =>
    rw [core_producer_ALGEBRA_actual_own_HIT_skips_GRAPH_and_ALL_PARTS_calls cache n loops value stored]
    exact ⟨models.2 n loops value stored, models⟩
  | none =>
    have graphs := core_producer_GRAPH_actual_all_natural_levels_IS_same_WHOLE_source_table cache models n loops
    rw [coreProducerAlgebraQuery, stored]
    dsimp only
    constructor
    · rw [graphs.1]
      rfl
    · constructor
      · exact graphs.2.1.1
      · intro bound flag value found
        dsimp only at found
        by_cases same : bound = n ∧ flag = loops
        · obtain ⟨rfl, rfl⟩ := same
          rw [ite_eq_left ⟨rfl, rfl⟩] at found
          rw [← Option.some.inj found, graphs.1]
          rfl
        · rw [ite_eq_right same] at found
          exact graphs.2.1.2 bound flag value found

/-- The literal post-algebra computation consumes the SAME returned D/E/S,
including the paired right-nested product, both integer assertions and the
written empty/singleton overwrites. -/
def coreProducerFraction (value : CoreProducerAlgebraValue) (bound : Nat)
    (singleSink loops : Bool) : List Rat :=
  let (D, E, S) := value
  if singleSink then
    let Pt := pointCiSource S
    let DPt := doublePointCiSource S
    let PtE := ciSourceMultiply Pt E
    let big := unlabeledOgfSource (ggfSourceMultiply PtE (ggfSourceMultiply PtE D))
    let euler := ordinaryEulerSource
      ((unlabeledOgfToIntsSource (unlabeledOgfSource S)).map (fun i : Int => (i : Rat)))
    let product := List.ofFn (fun n : Fin (bound + 1) =>
      ((List.range (n.val + 1)).map (fun i => euler.getD i 0 * big.getD (n.val - i) 0)).sum)
    let raw := List.ofFn (fun n : Fin (bound + 1) =>
      (unlabeledOgfSource DPt).getD n.val 0 -
        (unlabeledOgfSource (ciSourceMultiply Pt Pt)).getD n.val 0 + product.getD n.val 0)
    let out := raw.set 0 1
    if 1 ≤ bound then out.set 1 (if loops then 2 else 1) else out
  else unlabeledOgfSource (ggfSourceMultiply D (ciSourceMultiply (pointCiSource S) E))

def coreProducerBody (singleSink loops : Bool) (bound : Nat) : List Int :=
  if singleSink then pythonDoublyPointedSource loops bound else pythonPointedInitiallyProgram loops bound

theorem core_producer_SAME_D_E_S_literal_POINTED_and_PAIRED_fraction_BODIES
    (bound : Nat) (loops : Bool) :
    coreProducerFraction (pythonDigraphAlgebraSource loops bound) bound false loops =
      unlabeledOgfSource (pythonPointedInitiallyGraphSource loops bound) ∧
    coreProducerFraction (pythonDigraphAlgebraSource loops bound) bound true loops =
      pythonDoublyPointedFractionSource loops bound := ⟨rfl, rfl⟩

theorem core_producer_SAME_returned_D_E_S_derives_EVERY_final_and_inner_TO_INTS_assertion
    (cache : CoreProducerHelperCaches) (models : CoreProducerHelperModels cache)
    (bound : Nat) (singleSink loops : Bool) :
    (∀ x ∈ coreProducerFraction (coreProducerAlgebraQuery cache bound loops).fst bound singleSink loops,
      x.den = 1) ∧
    (singleSink = true → ∀ x ∈ unlabeledOgfSource (coreProducerAlgebraQuery cache bound loops).fst.snd.snd,
      x.den = 1) := by
  rw [(core_producer_ALGEBRA_actual_cached_D_E_S_retains_ENTIRE_source_values_and_nested_PARTS_effects
    cache models bound loops).1]
  constructor
  · cases singleSink with
    | false =>
      rw [(core_producer_SAME_D_E_S_literal_POINTED_and_PAIRED_fraction_BODIES bound loops).1]
      intro x member
      obtain ⟨row, within, same⟩ := List.mem_iff_getElem.mp member
      have bounded : row < bound + 1 := by
        rw [unlabeled_ogf_source_length, python_pointed_initially_graph_source_length] at within
        exact within
      rw [← same, List.getElem_eq_getD]
      exact python_pointed_initially_whole_integral_assert loops bound row bounded
    | true =>
      rw [(core_producer_SAME_D_E_S_literal_POINTED_and_PAIRED_fraction_BODIES bound loops).2]
      exact python_doubly_pointed_fraction_every_member_integral loops bound
  · intro _
    exact python_strong_ordinary_every_member_integral loops bound

def coreProducerBodyQuery (cache : CoreProducerHelperCaches) (bound : Nat)
    (singleSink loops : Bool) : List Int × CoreProducerHelperCaches :=
  let algebra := coreProducerAlgebraQuery cache bound loops
  (unlabeledOgfToIntsSource (coreProducerFraction algebra.fst bound singleSink loops), algebra.snd)

theorem core_producer_actual_BODY_consumes_returned_ALGEBRA_and_preserves_lower_memos
    (cache : CoreProducerHelperCaches) (models : CoreProducerHelperModels cache)
    (bound : Nat) (singleSink loops : Bool) :
    (coreProducerBodyQuery cache bound singleSink loops).fst = coreProducerBody singleSink loops bound ∧
      CoreProducerHelperModels (coreProducerBodyQuery cache bound singleSink loops).snd := by
  have algebra := core_producer_ALGEBRA_actual_cached_D_E_S_retains_ENTIRE_source_values_and_nested_PARTS_effects
    cache models bound loops
  refine ⟨?_, algebra.2⟩
  unfold coreProducerBodyQuery
  dsimp only
  rw [algebra.1]
  cases singleSink <;> rfl

/-- Effectful literal monotone wrapper. An outer hit skips the body and ALL
lower helper calls; recomputation stores only after those calls finish. -/
def coreProducerMonotoneQuery (helpers : CoreProducerHelperCaches)
    (cache : Bool → Option (List Int)) (bound : Nat) (singleSink loops : Bool) :
    (List Int × (Bool → Option (List Int))) × CoreProducerHelperCaches :=
  let compute := fun (_ : Unit) =>
    let body := coreProducerBodyQuery helpers bound singleSink loops
    ((body.fst, fun flag => if flag = loops then some body.fst else cache flag), body.snd)
  match cache loops with
  | none => compute ()
  | some current => if current.length ≤ bound then compute () else ((current, cache), helpers)

theorem core_producer_actual_OUTER_HIT_skips_BODY_ALGEBRA_GRAPH_and_ALL_PARTS
    (helpers : CoreProducerHelperCaches) (cache : Bool → Option (List Int))
    (bound : Nat) (singleSink loops : Bool) (current : List Int)
    (stored : cache loops = some current) (longer : bound < current.length) :
    coreProducerMonotoneQuery helpers cache bound singleSink loops = ((current, cache), helpers) := by
  simp only [coreProducerMonotoneQuery, stored, ite_eq_right (by omega : ¬ current.length ≤ bound)]

theorem core_producer_actual_EFFECTFUL_monotone_wrapper_projects_ENTIRE_source_cache_and_lower_effects
    (helpers : CoreProducerHelperCaches) (models : CoreProducerHelperModels helpers)
    (cache : Bool → Option (List Int)) (bound : Nat) (singleSink loops : Bool) :
    (coreProducerMonotoneQuery helpers cache bound singleSink loops).fst =
      coreCfgMonotoneSourceStep (coreProducerBody singleSink) cache bound loops ∧
    CoreProducerHelperModels (coreProducerMonotoneQuery helpers cache bound singleSink loops).snd := by
  have body := core_producer_actual_BODY_consumes_returned_ALGEBRA_and_preserves_lower_memos
    helpers models bound singleSink loops
  unfold coreProducerMonotoneQuery coreCfgMonotoneSourceStep
  cases cache loops with
  | none => exact ⟨by dsimp only; rw [body.1], body.2⟩
  | some current =>
    dsimp only
    split
    · exact ⟨by dsimp only; rw [body.1], body.2⟩
    · exact ⟨rfl, models⟩

structure CoreProducerRuntime where
  helpers : CoreProducerHelperCaches
  outer : CoreCfgSourceCaches

def coreProducerCold : CoreProducerRuntime := ⟨coreProducerHelperCold, coreCfgSourceCold⟩

def coreProducerCall (runtime : CoreProducerRuntime) (bound : Nat) (singleSink loops : Bool) :
    List Int × CoreProducerRuntime :=
  let result := coreProducerMonotoneQuery runtime.helpers
    (if singleSink then runtime.outer.paired else runtime.outer.pointed) bound singleSink loops
  (result.fst.fst, ⟨result.snd, if singleSink then {runtime.outer with paired := result.fst.snd}
    else {runtime.outer with pointed := result.fst.snd}⟩)

theorem core_producer_actual_CALL_joins_ALL_lower_memos_to_SAME_complete_outer_SOURCE_call
    (runtime : CoreProducerRuntime) (models : CoreProducerHelperModels runtime.helpers)
    (bound : Nat) (singleSink loops : Bool) :
    ((coreProducerCall runtime bound singleSink loops).fst,
      (coreProducerCall runtime bound singleSink loops).snd.outer) =
      (if singleSink then coreCfgSourcePairedCall runtime.outer bound loops
        else coreCfgSourcePointedCall runtime.outer bound loops) ∧
    CoreProducerHelperModels (coreProducerCall runtime bound singleSink loops).snd.helpers := by
  have result := core_producer_actual_EFFECTFUL_monotone_wrapper_projects_ENTIRE_source_cache_and_lower_effects
    runtime.helpers models (if singleSink then runtime.outer.paired else runtime.outer.pointed) bound singleSink loops
  refine ⟨?_, result.2⟩
  cases singleSink with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at result
    change ((coreProducerMonotoneQuery runtime.helpers runtime.outer.pointed bound false loops).fst.fst,
      {runtime.outer with pointed := (coreProducerMonotoneQuery runtime.helpers runtime.outer.pointed bound false loops).fst.snd}) = _
    rw [result.1]
    rfl
  | true =>
    simp only [ite_true] at result
    change ((coreProducerMonotoneQuery runtime.helpers runtime.outer.paired bound true loops).fst.fst,
      {runtime.outer with paired := (coreProducerMonotoneQuery runtime.helpers runtime.outer.paired bound true loops).fst.snd}) = _
    rw [result.1]
    rfl

def coreProducerCyclicIntQuery (runtime : CoreProducerRuntime) (n : Nat)
    (singleSink loops : Bool) : Int × CoreProducerRuntime :=
  if n = 0 then (1, runtime) else
    let call := coreProducerCall runtime n singleSink loops
    (call.fst.getD n 0, call.snd)

theorem core_producer_actual_PUBLIC_RAW_INTEGER_and_entire_CACHE_projection
    (runtime : CoreProducerRuntime) (models : CoreProducerHelperModels runtime.helpers)
    (n : Nat) (singleSink loops : Bool) :
    ((coreProducerCyclicIntQuery runtime n singleSink loops).fst,
      (coreProducerCyclicIntQuery runtime n singleSink loops).snd.outer) =
      coreCfgSourceCyclicIntQuery runtime.outer n singleSink loops ∧
    CoreProducerHelperModels (coreProducerCyclicIntQuery runtime n singleSink loops).snd.helpers := by
  unfold coreProducerCyclicIntQuery coreCfgSourceCyclicIntQuery
  split
  · exact ⟨rfl, models⟩
  · have call := core_producer_actual_CALL_joins_ALL_lower_memos_to_SAME_complete_outer_SOURCE_call
      runtime models n singleSink loops
    exact ⟨congrArg (fun result : List Int × CoreCfgSourceCaches => (result.fst.getD n 0, result.snd)) call.1, call.2⟩

inductive CoreProducerRequest where
  | parts (n : Nat)
  | graph (bound : Nat) (loops : Bool)
  | algebra (bound : Nat) (loops : Bool)
  | outer (bound : Nat) (singleSink loops : Bool)
  | cyclic (n : Nat) (singleSink loops : Bool)

def coreProducerOuterRequests : CoreProducerRequest → List CoreCfgSourceRequest
  | .parts _ | .graph _ _ | .algebra _ _ => []
  | .outer n false loops => [.pointed n loops]
  | .outer n true loops => [.paired n loops]
  | .cyclic n sink loops => [.cyclic n sink loops]

def coreProducerStep (runtime : CoreProducerRuntime) : CoreProducerRequest → CoreProducerRuntime
  | .parts n => {runtime with helpers := (coreProducerPartsQuery runtime.helpers n).snd}
  | .graph n loops => {runtime with helpers := (coreProducerGraphQuery runtime.helpers n loops).snd}
  | .algebra n loops => {runtime with helpers := (coreProducerAlgebraQuery runtime.helpers n loops).snd}
  | .outer n sink loops => (coreProducerCall runtime n sink loops).snd
  | .cyclic n sink loops => (coreProducerCyclicIntQuery runtime n sink loops).snd

def coreProducerHistory (requests : List CoreProducerRequest) : CoreProducerRuntime :=
  requests.foldl coreProducerStep coreProducerCold

theorem core_producer_EVERY_actual_helper_private_PUBLIC_STEP_preserves_memos_and_source_projection
    (runtime : CoreProducerRuntime) (models : CoreProducerHelperModels runtime.helpers)
    (request : CoreProducerRequest) :
    CoreProducerHelperModels (coreProducerStep runtime request).helpers ∧
      (coreProducerStep runtime request).outer =
        (coreProducerOuterRequests request).foldl coreCfgSourceStep runtime.outer := by
  cases request with
  | parts n => exact ⟨(core_producer_PARTS_actual_own_query_returns_ENTIRE_tuple_and_preserves_BOTH_helper_memos _ models n).2.1, rfl⟩
  | graph n loops => exact ⟨(core_producer_GRAPH_actual_all_natural_levels_IS_same_WHOLE_source_table _ models n loops).2.1, rfl⟩
  | algebra n loops => exact ⟨(core_producer_ALGEBRA_actual_cached_D_E_S_retains_ENTIRE_source_values_and_nested_PARTS_effects _ models n loops).2, rfl⟩
  | outer n sink loops =>
    have call := core_producer_actual_CALL_joins_ALL_lower_memos_to_SAME_complete_outer_SOURCE_call runtime models n sink loops
    refine ⟨call.2, ?_⟩
    have state := congrArg Prod.snd call.1
    cases sink <;> exact state
  | cyclic n sink loops =>
    have call := core_producer_actual_PUBLIC_RAW_INTEGER_and_entire_CACHE_projection runtime models n sink loops
    refine ⟨call.2, ?_⟩
    exact (congrArg Prod.snd call.1).trans
      (core_cfg_source_RAW_INTEGER_query_has_IDENTICAL_actual_returned_outer_caches runtime.outer n sink loops)

theorem core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join
    (requests : List CoreProducerRequest) :
    CoreProducerHelperModels (coreProducerHistory requests).helpers ∧
      (coreProducerHistory requests).outer = coreCfgSourceHistory (requests.flatMap coreProducerOuterRequests) := by
  have run : ∀ (items : List CoreProducerRequest) (runtime : CoreProducerRuntime), CoreProducerHelperModels runtime.helpers →
      CoreProducerHelperModels (items.foldl coreProducerStep runtime).helpers ∧
      (items.foldl coreProducerStep runtime).outer =
        (items.flatMap coreProducerOuterRequests).foldl coreCfgSourceStep runtime.outer := by
    intro items
    induction items with
    | nil => intro runtime models; exact ⟨models, rfl⟩
    | cons request rest ih =>
      intro runtime models
      have first := core_producer_EVERY_actual_helper_private_PUBLIC_STEP_preserves_memos_and_source_projection runtime models request
      have later := ih (coreProducerStep runtime request) first.1
      refine ⟨later.1, ?_⟩
      rw [List.flatMap_cons, List.foldl_append, ← first.2]
      exact later.2
  exact run requests coreProducerCold (by
    constructor <;> intro n <;> simp only [coreProducerCold, coreProducerHelperCold] <;> intros <;> contradiction)

theorem core_producer_ENTIRE_literal_BODY_lower_LRU_outer_CACHE_PUBLIC_every_history_COUNTS_original_graphs
    (requests : List CoreProducerRequest) (n : Nat) (singleSink loops : Bool) :
    (coreProducerCyclicIntQuery (coreProducerHistory requests) n singleSink loops).fst =
      (if n = 0 then 1 else if singleSink then (OeisPairedEndpointEntryNumber loops n : Int)
        else (entryReachOrbitCount (finListing n) loops : Int)) ∧
    CoreProducerHelperModels (coreProducerCyclicIntQuery (coreProducerHistory requests) n singleSink loops).snd.helpers ∧
    CoreCfgSourceCachesModels (coreProducerCyclicIntQuery (coreProducerHistory requests) n singleSink loops).snd.outer := by
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  have query := core_producer_actual_PUBLIC_RAW_INTEGER_and_entire_CACHE_projection _ history.1 n singleSink loops
  have value := congrArg Prod.fst query.1
  have state := congrArg Prod.snd query.1
  rw [history.2] at value state
  refine ⟨value.trans (core_cfg_source_ENTIRE_RAW_INTEGER_actual_BODY_CACHE_PUBLIC_after_EVERY_history_COUNTS_original_GRAPH_families
    _ n singleSink loops), query.2, ?_⟩
  dsimp only at state
  rw [state, core_cfg_source_RAW_INTEGER_query_has_IDENTICAL_actual_returned_outer_caches]
  exact (core_cfg_source_ENTIRE_actual_BODY_CACHE_CYCLIC_after_EVERY_COLD_mixed_history_COUNTS_original_GRAPH_families
    _ n singleSink loops).2

theorem core_producer_ENTIRE_literal_BODY_lower_LRU_outer_CACHE_PUBLIC_every_history_JOINS_THREE_assigned_interfaces
    (requests : List CoreProducerRequest) (n : Nat) :
    (coreProducerCyclicIntQuery (coreProducerHistory requests) n false true).fst = (A396854EntryNumber n : Int) ∧
    (coreProducerCyclicIntQuery (coreProducerHistory requests) n true false).fst = (A398207EntryNumber n : Int) ∧
    (coreProducerCyclicIntQuery (coreProducerHistory requests) n true true).fst = (A398256EntryNumber n : Int) := by
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  have query : ∀ sink loops, (coreProducerCyclicIntQuery (coreProducerHistory requests) n sink loops).fst =
      (coreCfgSourceCyclicIntQuery (coreCfgSourceHistory (requests.flatMap coreProducerOuterRequests)) n sink loops).fst := by
    intro sink loops
    exact (congrArg Prod.fst (core_producer_actual_PUBLIC_RAW_INTEGER_and_entire_CACHE_projection
      _ history.1 n sink loops).1).trans (congrArg (fun cache => (coreCfgSourceCyclicIntQuery cache n sink loops).fst) history.2)
  rw [query false true, query true false, query true true]
  exact core_cfg_source_ENTIRE_RAW_INTEGER_BODY_CACHE_PUBLIC_after_EVERY_history_JOINS_ALL_THREE_assigned_interfaces _ n

theorem core_cfg_source_DEGREE_other_monotone_consumer_HAS_identical_actual_FACTORY_protocol
    (cache : DegreeSourceSinkCache) (bound : Nat) (loops : Bool) :
    coreCfgMonotoneSourceStep pythonDegreeEndpointSource cache bound loops =
      degreeSourceSinkCacheStep cache bound loops := by
  unfold coreCfgMonotoneSourceStep degreeSourceSinkCacheStep
  cases cache loops <;> rfl

theorem core_producer_PUBLIC_ZERO_returns_ONE_before_ALL_outer_and_lower_calls
    (runtime : CoreProducerRuntime) (singleSink loops : Bool) :
    coreProducerCyclicIntQuery runtime 0 singleSink loops = (1, runtime) := rfl

theorem core_producer_ENTIRE_RAW_INTEGER_after_EVERY_lower_private_PUBLIC_history_IS_nonnegative
    (requests : List CoreProducerRequest) (n : Nat) (singleSink loops : Bool) :
    0 ≤ (coreProducerCyclicIntQuery (coreProducerHistory requests) n singleSink loops).fst := by
  rw [(core_producer_ENTIRE_literal_BODY_lower_LRU_outer_CACHE_PUBLIC_every_history_COUNTS_original_graphs
    requests n singleSink loops).1]
  split
  · omega
  · split <;> exact Int.natCast_nonneg _

theorem core_producer_ENTIRE_POSITIVE_PUBLIC_after_EVERY_lower_private_history_HAS_actual_strict_source_INDEX
    (requests : List CoreProducerRequest) (n : Nat) (positive : 0 < n) (singleSink loops : Bool) :
    ∃ (values : List Int) (next : CoreProducerRuntime) (within : n < values.length),
      coreProducerCall (coreProducerHistory requests) n singleSink loops = (values, next) ∧
      coreProducerCyclicIntQuery (coreProducerHistory requests) n singleSink loops =
        (values[n]'within, next) := by
  let runtime := coreProducerHistory requests
  let call := coreProducerCall runtime n singleSink loops
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  have projected := core_producer_actual_CALL_joins_ALL_lower_memos_to_SAME_complete_outer_SOURCE_call
    runtime history.1 n singleSink loops
  have outerModels : CoreCfgSourceCachesModels runtime.outer := by
    change CoreCfgSourceCachesModels (coreProducerHistory requests).outer
    rw [history.2]
    exact core_cfg_source_EVERY_COLD_mixed_history_DERIVES_BOTH_outer_memo_models _
  have within : n < call.fst.length := by
    have same := congrArg Prod.fst projected.1
    dsimp only at same
    change n < (coreProducerCall runtime n singleSink loops).fst.length
    rw [same]
    cases singleSink with
    | false => exact (core_cfg_source_POINTED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos
        _ outerModels n loops).2.1
    | true => exact (core_cfg_source_PAIRED_call_returns_ENTIRE_model_and_preserves_BOTH_outer_memos
        _ outerModels n loops).2.1
  refine ⟨call.fst, call.snd, within, rfl, ?_⟩
  rw [coreProducerCyclicIntQuery, ite_eq_right (by omega : n ≠ 0)]
  change (call.fst.getD n 0, call.snd) = (call.fst[n], call.snd)
  rw [List.getElem_eq_getD]

theorem core_producer_LITERAL_public_after_EVERY_lower_private_history_IS_original_CORE_dispatch
    (requests : List CoreProducerRequest) (dagQuery : Nat → Bool → Nat)
    (n : Nat) (singleSink loops : Bool) :
    some (coreProducerCyclicIntQuery (coreProducerHistory requests) n singleSink loops).fst.toNat =
      oeisNonisomorphicCfgSourceSelect dagQuery oeisPairedEndpointCoreQuery n singleSink false loops := by
  have history := core_producer_EVERY_COLD_mixed_lower_private_PUBLIC_history_DERIVES_full_memo_source_join requests
  have same := congrArg Prod.fst (core_producer_actual_PUBLIC_RAW_INTEGER_and_entire_CACHE_projection
    _ history.1 n singleSink loops).1
  dsimp only at same
  rw [history.2] at same
  rw [same, core_cfg_source_ENTIRE_RAW_INTEGER_after_EVERY_history_IS_EXACT_CAST_of_protected_NATURAL_count,
    Int.toNat_natCast]
  exact core_cfg_source_ENTIRE_actual_CYCLIC_after_EVERY_mixed_history_IS_SAME_literal_CORE_dispatch
    _ dagQuery n singleSink loops

end ReducibleFlow.Formal


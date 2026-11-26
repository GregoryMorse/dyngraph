module
public import StandaloneEverywhereDAGCountModels

@[expose] public section

set_option autoImplicit false
namespace ReducibleFlow.Formal

abbrev OptionalDAGSourceFamily (n sources : Nat) :=
  {graph : DAGraph (Fin n) // selectionSize (finListing n).elements (Source graph.val) = sources}

abbrev OptionalDAGSinkFamily (n sinks : Nat) :=
  {graph : DAGraph (Fin n) // selectionSize (finListing n).elements (Sink graph.val) = sinks}

noncomputable def optionalDagSourceListing (n sources : Nat) : FiniteListing (OptionalDAGSourceFamily n sources) :=
  subtypeListing (acyclicGraphListing (finListing n)) _

noncomputable def optionalDagSinkListing (n sinks : Nat) : FiniteListing (OptionalDAGSinkFamily n sinks) :=
  subtypeListing (acyclicGraphListing (finListing n)) _

noncomputable def optionalDagSourceNumber (n sources : Nat) : Nat := finiteCardinality ⟨optionalDagSourceListing n sources⟩

noncomputable def optionalDagSinkNumber (n sinks : Nat) : Nat := finiteCardinality ⟨optionalDagSinkListing n sinks⟩

/-- Exact reversal of each physical labeled arc, with both inverse maps. -/
def optionalDagSourceSinkReversal (n count : Nat) :
    LabelIso (OptionalDAGSourceFamily n count) (OptionalDAGSinkFamily n count) where
  forward graph := ⟨⟨fun a b => graph.val.val b a, acyclic_reverse graph.val.property⟩, graph.property⟩
  backward graph := ⟨⟨fun a b => graph.val.val b a, acyclic_reverse graph.val.property⟩, graph.property⟩
  left_inverse _ := rfl
  right_inverse _ := rfl

theorem optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps (n count : Nat) :
    optionalDagSourceNumber n count = optionalDagSinkNumber n count :=
  cardinality_bijection ⟨optionalDagSourceListing n count⟩ ⟨optionalDagSinkListing n count⟩
    (optionalDagSourceSinkReversal n count).forward (optionalDagSourceSinkReversal n count).backward
    (optionalDagSourceSinkReversal n count).left_inverse (optionalDagSourceSinkReversal n count).right_inverse

def optionalDagSourceHistory (requests : List Nat) : StandaloneEverywhereDAGState :=
  requests.foldl (fun state n => (standaloneEverywhereDAGSourceQuery n state).snd) []

theorem optional_DAG_EVERY_cold_cached_history_DERIVES_actual_source_cache_models (requests : List Nat) :
    StandaloneEverywhereDAGCacheModels (optionalDagSourceHistory requests) := by
  have run : ∀ (items : List Nat) (state : StandaloneEverywhereDAGState),
      StandaloneEverywhereDAGCacheModels state → StandaloneEverywhereDAGCacheModels
        (items.foldl (fun cache n => (standaloneEverywhereDAGSourceQuery n cache).snd) state) := by
    intro items
    induction items with
    | nil => intro state models; exact models
    | cons n rest ih =>
      intro state models
      exact ih _ (standalone_everywhere_dag_source_query_count_models n state models).2
  exact run requests [] standalone_everywhere_dag_empty_cache_models

/-- A single whole source table, with its actual recursive memo state, counts
EVERY weighted source/sink statistic over the original labeled DAG carrier. -/
theorem optional_DAG_actual_SOURCE_entire_cached_table_IS_original_labeled_graph_weighted_sum
    (n : Nat) (state : StandaloneEverywhereDAGState) (models : StandaloneEverywhereDAGCacheModels state)
    (observe : Nat × Nat → Int) :
    weightedTableObservation (standaloneEverywhereDAGSourceQuery n state).fst observe =
      ((acyclicGraphListing (finListing n)).elements.map (fun graph =>
        observe (selectionSize (finListing n).elements (Source graph.val),
          selectionSize (finListing n).elements (Sink graph.val)))).sum ∧
    StandaloneEverywhereDAGCacheModels (standaloneEverywhereDAGSourceQuery n state).snd := by
  have source := standalone_everywhere_dag_source_query_count_models n state models
  refine ⟨?_, source.2⟩
  rw [source.1]
  unfold standaloneEverywhereDAGCountObservation
  simp only [dag_source_sink_table_exact]
  have counted := dag_source_sink_weighted_sum (finListing n) (fun k l => observe (k, l))
  rw [fin_listing_length] at counted
  exact counted.symm

def optionalDagSourceRaw (state : StandaloneEverywhereDAGState) (n sources : Nat) : Int :=
  weightedTableObservation (standaloneEverywhereDAGSourceQuery n state).fst
    (fun key => if key.fst = sources then 1 else 0)

def optionalDagTotalRaw (state : StandaloneEverywhereDAGState) (n : Nat) : Int :=
  weightedTableObservation (standaloneEverywhereDAGSourceQuery n state).fst (fun _ => 1)

def optionalDagSourceNative (n sources : Nat) : Nat := (optionalDagSourceRaw [] n sources).toNat

def optionalDagSourceCachedNative (requests : List Nat) (n sources : Nat) : Nat :=
  (optionalDagSourceRaw (optionalDagSourceHistory requests) n sources).toNat

theorem optional_DAG_ENTIRE_actual_RAW_SOURCE_marginal_IS_literal_count_before_ANY_natural_conversion
    (n sources : Nat) (state : StandaloneEverywhereDAGState) (models : StandaloneEverywhereDAGCacheModels state) :
    optionalDagSourceRaw state n sources = (optionalDagSourceNumber n sources : Int) := by
  rw [optionalDagSourceRaw,
    (optional_DAG_actual_SOURCE_entire_cached_table_IS_original_labeled_graph_weighted_sum n state models _).1]
  exact finite_listing_indicator_count_integer (acyclicGraphListing (finListing n)) _

theorem optional_DAG_ENTIRE_source_marginal_native_and_cached_exports (n sources : Nat) (requests : List Nat) :
    optionalDagSourceNative n sources = optionalDagSourceNumber n sources ∧
    optionalDagSourceCachedNative requests n sources = optionalDagSourceNumber n sources := by
  unfold optionalDagSourceNative optionalDagSourceCachedNative
  rw [optional_DAG_ENTIRE_actual_RAW_SOURCE_marginal_IS_literal_count_before_ANY_natural_conversion
    n sources [] standalone_everywhere_dag_empty_cache_models,
    optional_DAG_ENTIRE_actual_RAW_SOURCE_marginal_IS_literal_count_before_ANY_natural_conversion
    n sources _ (optional_DAG_EVERY_cold_cached_history_DERIVES_actual_source_cache_models requests),
    Int.toNat_natCast]
  exact ⟨rfl, rfl⟩

theorem optional_DAG_actual_SOURCE_marginal_IS_exact_original_source_sink_table_SUM
    (n sources : Nat) (within : sources ≤ n) :
    optionalDagSourceRaw [] n sources = IntPrefixSum (n + 1) (fun sinks => dagSourceSinkTable n sources sinks) := by
  have model := (standalone_everywhere_dag_source_count_models n).1 (fun key => if key.fst = sources then 1 else 0)
  change optionalDagSourceRaw [] n sources = _ at model
  rw [model]
  unfold standaloneEverywhereDAGCountObservation
  have masked : (fun k => IntPrefixSum (n + 1) (fun l => dagSourceSinkTable n k l * (if k = sources then 1 else 0))) =
      (fun k => if k = sources then IntPrefixSum (n + 1) (fun l => dagSourceSinkTable n k l) else 0) := by
    funext k
    by_cases same : k = sources
    · simp only [same, ite_true, Int.mul_one]
    · simp only [same, ite_false, Int.mul_zero, IntPrefixSum, sum_map_zero_integer]
  rw [masked, int_prefix_sum_single (n + 1) sources (by omega)]

noncomputable def A003024EntryNumber (n : Nat) : Nat := finiteCardinality ⟨acyclicGraphListing (finListing n)⟩

def A003024Native (n : Nat) : Nat := (optionalDagTotalRaw [] n).toNat

theorem a003024_ENTIRE_actual_RAW_total_IS_all_labeled_DAG_count
    (n : Nat) (state : StandaloneEverywhereDAGState) (models : StandaloneEverywhereDAGCacheModels state) :
    optionalDagTotalRaw state n = (A003024EntryNumber n : Int) := by
  rw [optionalDagTotalRaw,
    (optional_DAG_actual_SOURCE_entire_cached_table_IS_original_labeled_graph_weighted_sum n state models _).1]
  exact finite_listing_ones_integer _

theorem a003024_ENTIRE_native_and_cached_exports (n : Nat) (requests : List Nat) :
    A003024Native n = A003024EntryNumber n ∧
      (optionalDagTotalRaw (optionalDagSourceHistory requests) n).toNat = A003024EntryNumber n := by
  rw [A003024Native, a003024_ENTIRE_actual_RAW_total_IS_all_labeled_DAG_count
    n [] standalone_everywhere_dag_empty_cache_models,
    a003024_ENTIRE_actual_RAW_total_IS_all_labeled_DAG_count
    n _ (optional_DAG_EVERY_cold_cached_history_DERIVES_actual_source_cache_models requests),
    Int.toNat_natCast]
  exact ⟨rfl, rfl⟩

theorem a003024_actual_SOURCE_total_IS_DOUBLE_source_sink_table_SUM (n : Nat) :
    optionalDagTotalRaw [] n = IntPrefixSum (n + 1) (fun sources =>
      IntPrefixSum (n + 1) (fun sinks => dagSourceSinkTable n sources sinks)) := by
  have model := (standalone_everywhere_dag_source_count_models n).1 (fun _ => 1)
  simpa only [optionalDagTotalRaw, standaloneEverywhereDAGCountObservation, Int.mul_one] using model

noncomputable def A003025EntryNumber (n : Nat) : Nat := optionalDagSinkNumber n 1
noncomputable def A003026EntryNumber (n : Nat) : Nat := optionalDagSinkNumber n 2
noncomputable def A060335EntryNumber (n : Nat) : Nat := optionalDagSinkNumber n 3
noncomputable def A058877EntryNumber (n : Nat) : Nat := optionalDagSourceNumber n (n - 1)
noncomputable def A060337EntryNumber (n : Nat) : Nat := optionalDagSourceNumber n (n - 2)

def A003025Native (n : Nat) : Nat := optionalDagSourceNative n 1
def A003026Native (n : Nat) : Nat := optionalDagSourceNative n 2
def A060335Native (n : Nat) : Nat := optionalDagSourceNative n 3
def A058877Native (n : Nat) : Nat := optionalDagSourceNative n (n - 1)
def A060337Native (n : Nat) : Nat := optionalDagSourceNative n (n - 2)

theorem optional_FIVE_DAG_SOURCE_marginals_ENTIRE_native_exports_WITH_explicit_OUT_POINT_reversal (n : Nat) :
    A003025Native n = A003025EntryNumber n ∧ A003026Native n = A003026EntryNumber n ∧
    A060335Native n = A060335EntryNumber n ∧ A058877Native n = A058877EntryNumber n ∧
    A060337Native n = A060337EntryNumber n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n 1 []).1.trans
      (optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps n 1)
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n 2 []).1.trans
      (optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps n 2)
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n 3 []).1.trans
      (optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps n 3)
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n (n - 1) []).1
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n (n - 2) []).1

noncomputable def A058876EntryNumber (n k : Nat) : Nat :=
  if 1 ≤ k ∧ k ≤ n then optionalDagSourceNumber n (n + 1 - k) else 0

def A058876Native (n k : Nat) : Nat :=
  if 1 ≤ k ∧ k ≤ n then optionalDagSourceNative n (n + 1 - k) else 0

def A058876NativeRow (n : Nat) : List Nat :=
  List.ofFn (fun k : Fin n => A058876Native n (k.val + 1))

theorem a058876_ENTIRE_literal_triangle_cell_native_export (n k : Nat) :
    A058876Native n k = A058876EntryNumber n k := by
  unfold A058876Native A058876EntryNumber
  split
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n (n + 1 - k) []).1
  · rfl

theorem a058876_ENTIRE_native_ROW_exact_source_convention (n k : Nat) (positive : 0 < k) (within : k ≤ n) :
    (A058876NativeRow n).getD (k - 1) 0 = optionalDagSourceNumber n (n + 1 - k) := by
  rw [A058876NativeRow, ← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn,
    show k - 1 + 1 = k from by omega, a058876_ENTIRE_literal_triangle_cell_native_export,
    A058876EntryNumber, ite_eq_left (by omega)]

def optionalDagTriangleSize : Nat → Nat
  | 0 => 0
  | n + 1 => optionalDagTriangleSize n + n + 1

def A058876NativeFlat : Nat → List Nat
  | 0 => []
  | n + 1 => A058876NativeFlat n ++ A058876NativeRow (n + 1)

theorem optional_DAG_triangle_size_monotone (a b : Nat) (within : a ≤ b) :
    optionalDagTriangleSize a ≤ optionalDagTriangleSize b := by
  induction b generalizing a with
  | zero =>
    have same : a = 0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases last : a = b + 1
    · subst a; exact Nat.le_refl _
    · have old := ih a (by omega)
      rw [optionalDagTriangleSize]
      omega

theorem optional_DAG_triangle_size_POSITIVE_step (n : Nat) (positive : 0 < n) :
    optionalDagTriangleSize n = optionalDagTriangleSize (n - 1) + n := by
  have step : optionalDagTriangleSize ((n - 1) + 1) = optionalDagTriangleSize (n - 1) + (n - 1) + 1 := rfl
  rw [show n - 1 + 1 = n from by omega] at step
  omega

theorem optional_DAG_triangle_size_exact_QUADRATIC (bound : Nat) :
    optionalDagTriangleSize bound = bound * (bound + 1) / 2 := by
  have twice : ∀ n, 2 * optionalDagTriangleSize n = n * (n + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [optionalDagTriangleSize, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at ih ⊢
      omega
  have counted := twice bound
  omega

theorem a058876_ENTIRE_FLAT_triangle_length (bound : Nat) :
    (A058876NativeFlat bound).length = optionalDagTriangleSize bound := by
  induction bound with
  | zero => rfl
  | succ bound ih =>
    rw [A058876NativeFlat, List.length_append, ih]
    change optionalDagTriangleSize bound + (List.ofFn (fun k : Fin (bound + 1) => _)).length = _
    rw [List.length_ofFn]
    rfl

theorem optional_DAG_native_append_getter_BEFORE (first second : List Nat) (index : Nat)
    (within : index < first.length) : (first ++ second).getD index 0 = first.getD index 0 := by
  rw [← List.getElem_eq_getD (h := by rw [List.length_append]; omega),
    List.getElem_append_left within, List.getElem_eq_getD]

theorem optional_DAG_native_append_getter_AFTER (first second : List Nat) (index : Nat)
    (within : index < second.length) : (first ++ second).getD (first.length + index) 0 = second.getD index 0 := by
  rw [← List.getElem_eq_getD (h := by rw [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left, List.getElem_eq_getD 0]

theorem a058876_ENTIRE_FLAT_triangle_ALL_ROW_column_getter
    (bound n k : Nat) (positive : 0 < n) (included : n ≤ bound) (column : 0 < k) (within : k ≤ n) :
    (A058876NativeFlat bound).getD (optionalDagTriangleSize (n - 1) + (k - 1)) 0 = A058876EntryNumber n k := by
  induction bound with
  | zero => omega
  | succ bound ih =>
    by_cases last : n = bound + 1
    · subst n
      rw [A058876NativeFlat, show bound + 1 - 1 = bound from by omega,
        ← a058876_ENTIRE_FLAT_triangle_length bound,
        optional_DAG_native_append_getter_AFTER _ _ (k - 1) (by
          change k - 1 < (List.ofFn (fun i : Fin (bound + 1) => _)).length
          rw [List.length_ofFn]; omega),
        a058876_ENTIRE_native_ROW_exact_source_convention (bound + 1) k column within,
        A058876EntryNumber, ite_eq_left (by omega)]
    · have earlier : n ≤ bound := by omega
      have step := optional_DAG_triangle_size_POSITIVE_step n positive
      have size := optional_DAG_triangle_size_monotone n bound earlier
      rw [A058876NativeFlat, optional_DAG_native_append_getter_BEFORE _ _ _ (by
        rw [a058876_ENTIRE_FLAT_triangle_length]; omega)]
      exact ih earlier

theorem a058876_ENTIRE_FLAT_published_ONE_based_triangular_index
    (bound n k : Nat) (positive : 0 < n) (included : n ≤ bound) (column : 0 < k) (within : k ≤ n) :
    (A058876NativeFlat bound).getD (n * (n - 1) / 2 + (k - 1)) 0 =
      optionalDagSourceNumber n (n + 1 - k) := by
  have position : optionalDagTriangleSize (n - 1) = n * (n - 1) / 2 := by
    rw [optional_DAG_triangle_size_exact_QUADRATIC, show n - 1 + 1 = n from by omega, Nat.mul_comm]
  rw [← position, a058876_ENTIRE_FLAT_triangle_ALL_ROW_column_getter bound n k positive included column within,
    A058876EntryNumber, ite_eq_left (by omega)]

theorem a058876_ENTIRE_FLAT_every_published_index_has_a_VALID_ROW_and_column
    (bound index : Nat) (within : index < (A058876NativeFlat bound).length) :
    ∃ n k, 0 < n ∧ n ≤ bound ∧ 0 < k ∧ k ≤ n ∧
      index = optionalDagTriangleSize (n - 1) + (k - 1) := by
  induction bound with
  | zero => cases within
  | succ bound ih =>
    by_cases previous : index < (A058876NativeFlat bound).length
    · obtain ⟨n, k, positive, included, column, wide, same⟩ := ih previous
      exact ⟨n, k, positive, by omega, column, wide, same⟩
    · have length : (A058876NativeFlat (bound + 1)).length =
          (A058876NativeFlat bound).length + (bound + 1) := by
        rw [A058876NativeFlat, List.length_append]
        change _ + (List.ofFn (fun i : Fin (bound + 1) => _)).length = _
        rw [List.length_ofFn]
      rw [length] at within
      refine ⟨bound + 1, index - (A058876NativeFlat bound).length + 1, by omega, by omega, by omega, by omega, ?_⟩
      rw [show bound + 1 - 1 = bound from by omega, ← a058876_ENTIRE_FLAT_triangle_length]
      omega

theorem optional_DAG_source_ZERO_impossible_at_every_POSITIVE_order (n : Nat) (positive : 0 < n) :
    optionalDagSourceNumber n 0 = 0 := by
  apply cardinality_empty
  intro graph
  have existsSource := dag_source_count_positive (finListing n) ⟨0, positive⟩ graph.val
  have empty := graph.property
  omega

theorem optional_FIVE_DAG_marginals_after_EVERY_cold_SOURCE_cache_history (requests : List Nat) (n : Nat) :
    optionalDagSourceCachedNative requests n 1 = A003025EntryNumber n ∧
    optionalDagSourceCachedNative requests n 2 = A003026EntryNumber n ∧
    optionalDagSourceCachedNative requests n 3 = A060335EntryNumber n ∧
    optionalDagSourceCachedNative requests n (n - 1) = A058877EntryNumber n ∧
    optionalDagSourceCachedNative requests n (n - 2) = A060337EntryNumber n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n 1 requests).2.trans
      (optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps n 1)
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n 2 requests).2.trans
      (optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps n 2)
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n 3 requests).2.trans
      (optional_DAG_ENTIRE_labeled_source_sink_count_equality_by_BOTH_arc_reversal_maps n 3)
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n (n - 1) requests).2
  · exact (optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n (n - 2) requests).2

theorem a058876_every_VALID_cell_after_EVERY_cold_SOURCE_cache_history
    (requests : List Nat) (n k : Nat) (column : 0 < k) (within : k ≤ n) :
    optionalDagSourceCachedNative requests n (n + 1 - k) = A058876EntryNumber n k := by
  rw [(optional_DAG_ENTIRE_source_marginal_native_and_cached_exports n (n + 1 - k) requests).2,
    A058876EntryNumber, ite_eq_left (by omega)]

def optionalDagOffsetNativeTable (native : Nat → Nat) (offset bound : Nat) : List Nat :=
  List.ofFn (fun index : Fin (bound + 1 - offset) => native (index.val + offset))

theorem optional_DAG_ENTIRE_offset_native_table_length_and_getter
    (native : Nat → Nat) (offset bound : Nat) :
    (optionalDagOffsetNativeTable native offset bound).length = bound + 1 - offset ∧
      ∀ n, offset ≤ n → n ≤ bound →
        (optionalDagOffsetNativeTable native offset bound).getD (n - offset) 0 = native n := by
  refine ⟨List.length_ofFn, ?_⟩
  intro n above within
  rw [optionalDagOffsetNativeTable,
    ← List.getElem_eq_getD (h := by rw [List.length_ofFn]; omega), List.getElem_ofFn,
    show n - offset + offset = n from by omega]

def A003024NativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A003024Native 0 bound
def A003025PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A003025Native 1 bound
def A003026PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A003026Native 2 bound
def A060335PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A060335Native 3 bound
def A058877PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A058877Native 1 bound
def A060337PositiveNativeTable (bound : Nat) : List Nat := optionalDagOffsetNativeTable A060337Native 3 bound

theorem optional_SIX_labeled_DAG_whole_TABLE_exports_AT_exact_published_OFFSETS (bound : Nat) :
    (∀ n, n ≤ bound → (A003024NativeTable bound).getD n 0 = A003024EntryNumber n) ∧
    (∀ n, 1 ≤ n → n ≤ bound → (A003025PositiveNativeTable bound).getD (n - 1) 0 = A003025EntryNumber n) ∧
    (∀ n, 2 ≤ n → n ≤ bound → (A003026PositiveNativeTable bound).getD (n - 2) 0 = A003026EntryNumber n) ∧
    (∀ n, 3 ≤ n → n ≤ bound → (A060335PositiveNativeTable bound).getD (n - 3) 0 = A060335EntryNumber n) ∧
    (∀ n, 1 ≤ n → n ≤ bound → (A058877PositiveNativeTable bound).getD (n - 1) 0 = A058877EntryNumber n) ∧
    (∀ n, 3 ≤ n → n ≤ bound → (A060337PositiveNativeTable bound).getD (n - 3) 0 = A060337EntryNumber n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n within
    have value := (optional_DAG_ENTIRE_offset_native_table_length_and_getter A003024Native 0 bound).2 n (by omega) within
    simpa only [A003024NativeTable, Nat.sub_zero, (a003024_ENTIRE_native_and_cached_exports n []).1] using value
  · intro n above within
    exact ((optional_DAG_ENTIRE_offset_native_table_length_and_getter A003025Native 1 bound).2 n above within).trans
      (optional_FIVE_DAG_SOURCE_marginals_ENTIRE_native_exports_WITH_explicit_OUT_POINT_reversal n).1
  · intro n above within
    exact ((optional_DAG_ENTIRE_offset_native_table_length_and_getter A003026Native 2 bound).2 n above within).trans
      (optional_FIVE_DAG_SOURCE_marginals_ENTIRE_native_exports_WITH_explicit_OUT_POINT_reversal n).2.1
  · intro n above within
    exact ((optional_DAG_ENTIRE_offset_native_table_length_and_getter A060335Native 3 bound).2 n above within).trans
      (optional_FIVE_DAG_SOURCE_marginals_ENTIRE_native_exports_WITH_explicit_OUT_POINT_reversal n).2.2.1
  · intro n above within
    exact ((optional_DAG_ENTIRE_offset_native_table_length_and_getter A058877Native 1 bound).2 n above within).trans
      (optional_FIVE_DAG_SOURCE_marginals_ENTIRE_native_exports_WITH_explicit_OUT_POINT_reversal n).2.2.2.1
  · intro n above within
    exact ((optional_DAG_ENTIRE_offset_native_table_length_and_getter A060337Native 3 bound).2 n above within).trans
      (optional_FIVE_DAG_SOURCE_marginals_ENTIRE_native_exports_WITH_explicit_OUT_POINT_reversal n).2.2.2.2

theorem optional_DAG_triangle_size_covers_ALL_positive_flat_indices (bound : Nat) :
    bound ≤ optionalDagTriangleSize bound := by
  cases bound with
  | zero => exact Nat.le_refl _
  | succ bound => rw [optionalDagTriangleSize]; omega

/-- Uniform OEIS flat-index bound: the triangle returns positions1..bound,
while A058876NativeFlat explicitly returns complete rows1..bound. -/
def A058876NativeSequence (bound : Nat) : List Nat := (A058876NativeFlat bound).take bound

theorem a058876_ENTIRE_flat_index_sequence_length (bound : Nat) :
    (A058876NativeSequence bound).length = bound := by
  rw [A058876NativeSequence, List.length_take, a058876_ENTIRE_FLAT_triangle_length,
    Nat.min_eq_left (optional_DAG_triangle_size_covers_ALL_positive_flat_indices bound)]

theorem a058876_ENTIRE_flat_index_sequence_ALL_ROW_column_getter
    (bound n k : Nat) (positive : 0 < n) (column : 0 < k) (within : k ≤ n)
    (included : n * (n - 1) / 2 + k ≤ bound) :
    (A058876NativeSequence bound).getD (n * (n - 1) / 2 + (k - 1)) 0 =
      optionalDagSourceNumber n (n + 1 - k) := by
  have before : optionalDagTriangleSize (n - 1) = n * (n - 1) / 2 := by
    rw [optional_DAG_triangle_size_exact_QUADRATIC, show n - 1 + 1 = n from by omega, Nat.mul_comm]
  have first := optional_DAG_triangle_size_covers_ALL_positive_flat_indices (n - 1)
  have rowWithin : n ≤ bound := by rw [before] at first; omega
  rw [A058876NativeSequence, ← List.getElem_eq_getD (h := by
    rw [List.length_take, a058876_ENTIRE_FLAT_triangle_length]
    have length := optional_DAG_triangle_size_covers_ALL_positive_flat_indices bound
    omega), List.getElem_take, List.getElem_eq_getD]
  exact a058876_ENTIRE_FLAT_published_ONE_based_triangular_index bound n k positive rowWithin column within

theorem a058877_published_FIRST_value_is_ZERO (bound : Nat) (included : 1 ≤ bound) :
    (A058877PositiveNativeTable bound).getD 0 0 = 0 := by
  have first := (optional_SIX_labeled_DAG_whole_TABLE_exports_AT_exact_published_OFFSETS bound).2.2.2.2.1 1 (Nat.le_refl 1) included
  change (A058877PositiveNativeTable bound).getD 0 0 = optionalDagSourceNumber 1 0 at first
  exact first.trans (optional_DAG_source_ZERO_impossible_at_every_POSITIVE_order 1 (by omega))

def optionalDagMarginalAdapterSequence (entry : String) (bound : Nat) : Option (List Nat) :=
  if entry = "A003024" then some (A003024NativeTable bound)
  else if entry = "A058876" then some (A058876NativeSequence bound)
  else if entry = "A003025" then some (A003025PositiveNativeTable bound)
  else if entry = "A003026" then some (A003026PositiveNativeTable bound)
  else if entry = "A060335" then some (A060335PositiveNativeTable bound)
  else if entry = "A058877" then some (A058877PositiveNativeTable bound)
  else if entry = "A060337" then some (A060337PositiveNativeTable bound) else none

theorem optional_SEVEN_labeled_DAG_LITERAL_ID_selectors (bound : Nat) :
    optionalDagMarginalAdapterSequence "A003024" bound = some (A003024NativeTable bound) ∧
    optionalDagMarginalAdapterSequence "A058876" bound = some (A058876NativeSequence bound) ∧
    optionalDagMarginalAdapterSequence "A003025" bound = some (A003025PositiveNativeTable bound) ∧
    optionalDagMarginalAdapterSequence "A003026" bound = some (A003026PositiveNativeTable bound) ∧
    optionalDagMarginalAdapterSequence "A060335" bound = some (A060335PositiveNativeTable bound) ∧
    optionalDagMarginalAdapterSequence "A058877" bound = some (A058877PositiveNativeTable bound) ∧
    optionalDagMarginalAdapterSequence "A060337" bound = some (A060337PositiveNativeTable bound) := by
  simp only [optionalDagMarginalAdapterSequence, String.reduceEq, ite_true, ite_false, and_self]

theorem optional_SEVEN_labeled_DAG_unknown_ID_fails_closed (entry : String) (bound : Nat)
    (all : entry ≠ "A003024" ∧ entry ≠ "A058876" ∧ entry ≠ "A003025" ∧ entry ≠ "A003026" ∧
      entry ≠ "A060335" ∧ entry ≠ "A058877" ∧ entry ≠ "A060337") :
    optionalDagMarginalAdapterSequence entry bound = none := by
  simp only [optionalDagMarginalAdapterSequence, all.1, all.2.1, all.2.2.1, all.2.2.2.1,
    all.2.2.2.2.1, all.2.2.2.2.2.1, all.2.2.2.2.2.2, ite_false]

theorem a058876_ENTIRE_flat_triangle_VALID_coordinates_HAVE_UNIQUE_indices
    (n k m l : Nat) (nPositive : 0 < n) (mPositive : 0 < m)
    (kPositive : 0 < k) (lPositive : 0 < l) (kWithin : k ≤ n) (lWithin : l ≤ m)
    (same : optionalDagTriangleSize (n - 1) + (k - 1) = optionalDagTriangleSize (m - 1) + (l - 1)) :
    n = m ∧ k = l := by
  have nStep := optional_DAG_triangle_size_POSITIVE_step n nPositive
  have mStep := optional_DAG_triangle_size_POSITIVE_step m mPositive
  have rows : n = m := by
    by_cases equal : n = m
    · exact equal
    · by_cases before : n < m
      · have order := optional_DAG_triangle_size_monotone n (m - 1) (by omega)
        omega
      · have order := optional_DAG_triangle_size_monotone m (n - 1) (by omega)
        omega
  subst m
  exact ⟨rfl, by omega⟩

theorem optional_DAG_actual_RAW_marginal_and_total_are_NONNEGATIVE_without_clamping
    (requests : List Nat) (n sources : Nat) :
    0 ≤ optionalDagSourceRaw (optionalDagSourceHistory requests) n sources ∧
    0 ≤ optionalDagTotalRaw (optionalDagSourceHistory requests) n := by
  have models := optional_DAG_EVERY_cold_cached_history_DERIVES_actual_source_cache_models requests
  rw [optional_DAG_ENTIRE_actual_RAW_SOURCE_marginal_IS_literal_count_before_ANY_natural_conversion n sources _ models,
    a003024_ENTIRE_actual_RAW_total_IS_all_labeled_DAG_count n _ models]
  exact ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩

end ReducibleFlow.Formal


module
public import DegreeSourceSinkTwoBoundary

@[expose] public section

/-! Exact literal/count/ACTUAL _init_finally_v/native/core/cache/positive
table/name/flag/offset A398257 certificate. No standalone PROGRAM or
CPython execution claim; all entry counts are whole plain graph quotients. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def oeisDegreeSourceSinkCoreQuery (n : Nat) (loops : Bool) : Nat :=
  if n = 0 then 1 else ((pythonDegreeEndpointSource loops n).getD n 0).toNat

def oeisDegreeSourceSinkCachedQuery (requests : List (Nat × Bool)) (n : Nat) (loops : Bool) : Nat :=
  if n = 0 then 1 else ((degreeSourceSinkCacheStep (degreeSourceSinkChronologicalCache requests) n loops).fst.getD n 0).toNat

noncomputable def A398257EntryNumber (n : Nat) : Nat := OeisDegreeSourceSinkEntryNumber true n

def A398257Native (n : Nat) : Nat := oeisDegreeSourceSinkCoreQuery n true

def A398257CachedQuery (requests : List (Nat × Bool)) (n : Nat) : Nat :=
  oeisDegreeSourceSinkCachedQuery requests n true

theorem oeis_degree_source_sink_whole_core_native_export (loops : Bool) (n : Nat) :
    oeisDegreeSourceSinkCoreQuery n loops = OeisDegreeSourceSinkEntryNumber loops n := by
  unfold oeisDegreeSourceSinkCoreQuery
  by_cases empty : n = 0
  · subst n
    rfl
  · rw [ite_eq_right empty, oeis_degree_source_sink_actual_whole_native_count loops n n (Nat.le_refl _), Int.toNat_natCast]

theorem oeis_degree_source_sink_whole_cached_native_export (requests : List (Nat × Bool)) (loops : Bool) (n : Nat) :
    oeisDegreeSourceSinkCachedQuery requests n loops = OeisDegreeSourceSinkEntryNumber loops n := by
  unfold oeisDegreeSourceSinkCachedQuery
  by_cases empty : n = 0
  · subst n
    rfl
  · rw [ite_eq_right empty, degree_source_sink_actual_chronological_cached_query, Int.toNat_natCast]

theorem a398257_whole_literal_count (n : Nat) (positive : 0 < n) :
    A398257EntryNumber n = finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing true n⟩ := by
  unfold A398257EntryNumber OeisDegreeSourceSinkEntryNumber
  rw [ite_eq_right (by omega : n ≠ 0)]

theorem a398257_whole_native_export (n : Nat) : A398257Native n = A398257EntryNumber n :=
  oeis_degree_source_sink_whole_core_native_export true n

theorem a398257_actual_cached_native_export (requests : List (Nat × Bool)) (n : Nat) :
    A398257CachedQuery requests n = A398257EntryNumber n :=
  oeis_degree_source_sink_whole_cached_native_export requests true n

theorem oeis_degree_source_sink_whole_arbitrary_frame_export (vertices : FiniteListing V) (loops : Bool)
    (positive : 0 < vertices.elements.length) :
    oeisDegreeSourceSinkCoreQuery vertices.elements.length loops =
      finiteCardinality ⟨degreeSourceSinkPlainOrbitListing vertices loops⟩ := by
  rw [oeis_degree_source_sink_whole_core_native_export, oeis_degree_source_sink_whole_literal_entry_number,
    degreeSourceSinkPublicCount, ite_eq_right (by omega : vertices.elements.length ≠ 0),
    cardinality_from_listing _ (degreeSourceSinkPlainOrbitListing vertices loops)]
  have canonical := degree_source_sink_entire_literal_formula_fraction_count (finListing vertices.elements.length) loops
  rw [fin_listing_length] at canonical
  have actual := degree_source_sink_entire_literal_formula_fraction_count vertices loops
  exact Int.natCast_inj.mp (Rat.intCast_inj.mp (canonical.symm.trans actual))

def oeisDegreeSourceSinkNativeTable (loops : Bool) (bound : Nat) : List Nat :=
  (pythonDegreeEndpointSource loops bound).map Int.toNat

def oeisDegreeSourceSinkPositiveTable (loops : Bool) (bound : Nat) : List Nat :=
  let values := pythonDegreeEndpointSource loops bound
  List.ofFn (fun row : Fin bound => (values.getD (row.val + 1) 0).toNat)

def A398257NativeTable (bound : Nat) : List Nat := oeisDegreeSourceSinkNativeTable true bound

def A398257PositiveNativeTable (bound : Nat) : List Nat := oeisDegreeSourceSinkPositiveTable true bound

theorem oeis_degree_source_sink_native_table_length (loops : Bool) (bound : Nat) :
    (oeisDegreeSourceSinkNativeTable loops bound).length = bound + 1 := by
  rw [oeisDegreeSourceSinkNativeTable, List.length_map, python_degree_endpoint_source_length]

theorem oeis_degree_source_sink_complete_native_table_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (oeisDegreeSourceSinkNativeTable loops bound).getD n 0 = OeisDegreeSourceSinkEntryNumber loops n := by
  unfold oeisDegreeSourceSinkNativeTable
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, python_degree_endpoint_source_length]; omega), List.getElem_map,
    List.getElem_eq_getD, oeis_degree_source_sink_actual_whole_native_count loops bound n bounded, Int.toNat_natCast]

theorem a398257_complete_native_table_getter (bound n : Nat) (bounded : n ≤ bound) :
    (A398257NativeTable bound).getD n 0 = A398257EntryNumber n :=
  oeis_degree_source_sink_complete_native_table_getter true bound n bounded

theorem oeis_degree_source_sink_positive_table_length (loops : Bool) (bound : Nat) :
    (oeisDegreeSourceSinkPositiveTable loops bound).length = bound := List.length_ofFn

theorem oeis_degree_source_sink_complete_positive_table_getter (loops : Bool) (bound n : Nat)
    (positive : 0 < n) (bounded : n ≤ bound) :
    (oeisDegreeSourceSinkPositiveTable loops bound).getD (n - 1) 0 = OeisDegreeSourceSinkEntryNumber loops n := by
  rw [← List.getElem_eq_getD (h := by rw [oeis_degree_source_sink_positive_table_length]; omega)]
  unfold oeisDegreeSourceSinkPositiveTable
  rw [List.getElem_ofFn, show n - 1 + 1 = n from by omega,
    oeis_degree_source_sink_actual_whole_native_count loops bound n bounded, Int.toNat_natCast]

theorem a398257_complete_positive_native_table_getter (bound n : Nat) (positive : 0 < n) (bounded : n ≤ bound) :
    (A398257PositiveNativeTable bound).getD (n - 1) 0 = A398257EntryNumber n :=
  oeis_degree_source_sink_complete_positive_table_getter true bound n positive bounded

theorem a398257_literal_singleton_count : A398257EntryNumber 1 = 1 :=
  oeis_degree_source_sink_literal_singleton_count true

theorem a398257_literal_two_count : A398257EntryNumber 2 = 1 :=
  oeis_degree_source_sink_literal_two_count true

theorem a398257_offset_one : A398257Native 1 = 1 :=
  (a398257_whole_native_export 1).trans a398257_literal_singleton_count

theorem a398257_two_native : A398257Native 2 = 1 :=
  (a398257_whole_native_export 2).trans a398257_literal_two_count

theorem a398257_core_empty_query : A398257Native 0 = 1 := rfl

theorem a398257_literal_empty_family : finiteCardinality ⟨oeisDegreeSourceSinkFamilyListing true 0⟩ = 0 :=
  oeis_degree_source_sink_empty_literal_family true

theorem a398257_ordinary_normalized_literal_count (n : Nat) (positive : 0 < n) :
    endpointOrdinaryContentTrace (degreeEndpointFivePlacementContent true) n = (A398257EntryNumber n : Int) := by
  rw [A398257EntryNumber, oeis_degree_source_sink_whole_literal_entry_number, degreeSourceSinkPublicCount,
    ite_eq_right (by omega : n ≠ 0)]
  have counted := degree_source_sink_entire_literal_formula_fraction_count (finListing n) true
  rw [fin_listing_length] at counted
  exact counted

def oeisDegreeSourceSinkNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_single_source_sink_loops" then some (A398257PositiveNativeTable bound) else none

theorem a398257_literal_name_selector (bound : Nat) :
    oeisDegreeSourceSinkNativeSequence "unlabeled_single_source_sink_loops" bound = some (A398257PositiveNativeTable bound) := by
  unfold oeisDegreeSourceSinkNativeSequence
  rw [ite_eq_left rfl]

def oeisNonisomorphicSingleSourceSelect (dagQuery sourceQuery sinkQuery : Nat → Bool → Nat)
    (n : Nat) (singleSink dag loops : Bool) : Option Nat :=
  if dag then (if loops then none else some (dagQuery n singleSink))
  else if n = 0 then some 1 else some (if singleSink then sinkQuery n loops else sourceQuery n loops)

theorem oeis_degree_source_sink_literal_core_flag_selector (dagQuery sourceQuery : Nat → Bool → Nat) (n : Nat) (loops : Bool) :
    oeisNonisomorphicSingleSourceSelect dagQuery sourceQuery oeisDegreeSourceSinkCoreQuery n true false loops =
      some (oeisDegreeSourceSinkCoreQuery n loops) := by
  unfold oeisNonisomorphicSingleSourceSelect
  simp only [Bool.false_eq_true, ite_false, ite_true]
  by_cases empty : n = 0
  · rw [ite_eq_left empty, oeisDegreeSourceSinkCoreQuery, ite_eq_left empty]
  · rw [ite_eq_right empty]

theorem a398257_literal_core_flag_selector (dagQuery sourceQuery : Nat → Bool → Nat) (n : Nat) :
    oeisNonisomorphicSingleSourceSelect dagQuery sourceQuery oeisDegreeSourceSinkCoreQuery n true false true =
      some (A398257Native n) :=
  oeis_degree_source_sink_literal_core_flag_selector dagQuery sourceQuery n true

theorem oeis_degree_source_sink_literal_endpoint_loops_absent (edges : V → V → Prop)
    (source sink : V) (valid : Source edges source ∧ Sink edges sink ∧ Flow edges source ∧ ∀ vertex, Reach edges vertex sink) :
    ¬ edges source source ∧ ¬ edges sink sink := ⟨valid.1 source, valid.2.1 sink⟩

end ReducibleFlow.Formal


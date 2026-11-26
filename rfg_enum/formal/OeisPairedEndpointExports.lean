module
public import DoublyPointedEntryCache
public import OeisPointedRootReachExports

@[expose] public section

/-! Exact A398207/A398256 literal/count/whole native/core/cache/table/offset
exports. The source selects single_sink=True, dag=False; both loop flags
and the public n=0 bootstrap are retained. Separate standalone PROGRAM open. -/
namespace ReducibleFlow.Formal
variable {V : Type}

def oeisPairedEndpointCoreQuery (n : Nat) (loops : Bool) : Nat :=
  if n = 0 then 1 else ((pythonDoublyPointedSource loops n).getD n 0).toNat

def oeisPairedEndpointCachedQuery (requests : List (Nat × Bool)) (n : Nat) (loops : Bool) : Nat :=
  if n = 0 then 1 else ((doublyPointedCacheStep (doublyPointedCacheRun requests) n loops).fst.getD n 0).toNat

noncomputable def A398207EntryNumber (n : Nat) : Nat := OeisPairedEndpointEntryNumber false n
noncomputable def A398256EntryNumber (n : Nat) : Nat := OeisPairedEndpointEntryNumber true n

def A398207Native (n : Nat) : Nat := oeisPairedEndpointCoreQuery n false
def A398256Native (n : Nat) : Nat := oeisPairedEndpointCoreQuery n true

def A398207CachedQuery (requests : List (Nat × Bool)) (n : Nat) : Nat := oeisPairedEndpointCachedQuery requests n false
def A398256CachedQuery (requests : List (Nat × Bool)) (n : Nat) : Nat := oeisPairedEndpointCachedQuery requests n true

theorem oeis_paired_endpoint_whole_core_native_export (loops : Bool) (n : Nat) :
    oeisPairedEndpointCoreQuery n loops = OeisPairedEndpointEntryNumber loops n := by
  unfold oeisPairedEndpointCoreQuery
  by_cases empty : n = 0
  · subst n
    rfl
  · rw [ite_eq_right empty, oeis_paired_endpoint_actual_whole_native_count loops n n (Nat.le_refl _), Int.toNat_natCast]

theorem oeis_paired_endpoint_whole_cached_native_export (requests : List (Nat × Bool)) (loops : Bool) (n : Nat) :
    oeisPairedEndpointCachedQuery requests n loops = OeisPairedEndpointEntryNumber loops n := by
  unfold oeisPairedEndpointCachedQuery
  by_cases empty : n = 0
  · subst n
    rfl
  · rw [ite_eq_right empty, doubly_pointed_actual_cached_query, Int.toNat_natCast]

theorem a398207_whole_native_export (n : Nat) : A398207Native n = A398207EntryNumber n :=
  oeis_paired_endpoint_whole_core_native_export false n

theorem a398256_whole_native_export (n : Nat) : A398256Native n = A398256EntryNumber n :=
  oeis_paired_endpoint_whole_core_native_export true n

theorem a398207_actual_cached_native_export (requests : List (Nat × Bool)) (n : Nat) :
    A398207CachedQuery requests n = A398207EntryNumber n := oeis_paired_endpoint_whole_cached_native_export requests false n

theorem a398256_actual_cached_native_export (requests : List (Nat × Bool)) (n : Nat) :
    A398256CachedQuery requests n = A398256EntryNumber n := oeis_paired_endpoint_whole_cached_native_export requests true n

theorem oeis_paired_endpoint_whole_arbitrary_frame_export (vertices : FiniteListing V) (loops : Bool)
    (size : 2 ≤ vertices.elements.length) :
    oeisPairedEndpointCoreQuery vertices.elements.length loops =
      finiteCardinality ⟨pairedEndpointFamilyOrbitListing vertices loops⟩ := by
  rw [oeis_paired_endpoint_whole_core_native_export, oeis_paired_endpoint_whole_literal_distinct_count loops _ size,
    cardinality_from_listing _ (pairedEndpointFamilyOrbitListing vertices loops)]
  have canonical := paired_endpoint_entire_literal_formula_fraction_count (finListing vertices.elements.length) loops
  rw [fin_listing_length] at canonical
  have actual := paired_endpoint_entire_literal_formula_fraction_count vertices loops
  exact Int.natCast_inj.mp (Rat.intCast_inj.mp (canonical.symm.trans actual))

def oeisPairedEndpointNativeTable (loops : Bool) (bound : Nat) : List Nat :=
  (pythonDoublyPointedSource loops bound).map Int.toNat

def oeisPairedEndpointPositiveTable (loops : Bool) (bound : Nat) : List Nat :=
  let values := pythonDoublyPointedSource loops bound
  List.ofFn (fun row : Fin bound => (values.getD (row.val + 1) 0).toNat)

def A398207PositiveNativeTable (bound : Nat) : List Nat := oeisPairedEndpointPositiveTable false bound
def A398256PositiveNativeTable (bound : Nat) : List Nat := oeisPairedEndpointPositiveTable true bound

theorem oeis_paired_endpoint_native_table_length (loops : Bool) (bound : Nat) :
    (oeisPairedEndpointNativeTable loops bound).length = bound + 1 := by
  rw [oeisPairedEndpointNativeTable, List.length_map, python_doubly_pointed_source_length]

theorem oeis_paired_endpoint_complete_native_table_getter (loops : Bool) (bound n : Nat) (bounded : n ≤ bound) :
    (oeisPairedEndpointNativeTable loops bound).getD n 0 = OeisPairedEndpointEntryNumber loops n := by
  unfold oeisPairedEndpointNativeTable
  rw [← List.getElem_eq_getD (h := by rw [List.length_map, python_doubly_pointed_source_length]; omega), List.getElem_map,
    List.getElem_eq_getD, oeis_paired_endpoint_actual_whole_native_count loops bound n bounded, Int.toNat_natCast]

theorem oeis_paired_endpoint_positive_table_length (loops : Bool) (bound : Nat) :
    (oeisPairedEndpointPositiveTable loops bound).length = bound := List.length_ofFn

theorem oeis_paired_endpoint_complete_positive_table_getter (loops : Bool) (bound n : Nat)
    (positive : 0 < n) (bounded : n ≤ bound) :
    (oeisPairedEndpointPositiveTable loops bound).getD (n - 1) 0 = OeisPairedEndpointEntryNumber loops n := by
  rw [← List.getElem_eq_getD (h := by rw [oeis_paired_endpoint_positive_table_length]; omega)]
  unfold oeisPairedEndpointPositiveTable
  rw [List.getElem_ofFn, show n - 1 + 1 = n from by omega,
    oeis_paired_endpoint_actual_whole_native_count loops bound n bounded, Int.toNat_natCast]

theorem a398207_complete_positive_native_table_getter (bound n : Nat) (positive : 0 < n) (bounded : n ≤ bound) :
    (A398207PositiveNativeTable bound).getD (n - 1) 0 = A398207EntryNumber n :=
  oeis_paired_endpoint_complete_positive_table_getter false bound n positive bounded

theorem a398256_complete_positive_native_table_getter (bound n : Nat) (positive : 0 < n) (bounded : n ≤ bound) :
    (A398256PositiveNativeTable bound).getD (n - 1) 0 = A398256EntryNumber n :=
  oeis_paired_endpoint_complete_positive_table_getter true bound n positive bounded

theorem a398207_literal_singleton_count : A398207EntryNumber 1 = 1 := oeis_paired_endpoint_literal_singleton_count false

theorem a398256_literal_singleton_count : A398256EntryNumber 1 = 2 := oeis_paired_endpoint_literal_singleton_count true

theorem a398207_offset_one : A398207Native 1 = 1 := (a398207_whole_native_export 1).trans a398207_literal_singleton_count

theorem a398256_offset_one : A398256Native 1 = 2 := (a398256_whole_native_export 1).trans a398256_literal_singleton_count

theorem a398207_core_empty_query : A398207Native 0 = 1 := rfl

theorem a398256_core_empty_query : A398256Native 0 = 1 := rfl

def oeisPairedEndpointNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_cfgs_single_sink" then some (A398207PositiveNativeTable bound)
  else if name = "unlabeled_cfgs_single_sink_loops" then some (A398256PositiveNativeTable bound) else none

theorem a398207_literal_name_selector (bound : Nat) :
    oeisPairedEndpointNativeSequence "unlabeled_cfgs_single_sink" bound = some (A398207PositiveNativeTable bound) := by
  unfold oeisPairedEndpointNativeSequence
  rw [ite_eq_left rfl]

theorem a398256_literal_name_selector (bound : Nat) :
    oeisPairedEndpointNativeSequence "unlabeled_cfgs_single_sink_loops" bound = some (A398256PositiveNativeTable bound) := by
  unfold oeisPairedEndpointNativeSequence
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem oeis_paired_endpoint_literal_core_flag_selector (dagQuery : Nat → Bool → Nat) (n : Nat) (loops : Bool) :
    oeisNonisomorphicCfgSourceSelect dagQuery oeisPairedEndpointCoreQuery n true false loops =
      some (oeisPairedEndpointCoreQuery n loops) := by
  unfold oeisNonisomorphicCfgSourceSelect
  simp only [Bool.false_eq_true, ite_false, ite_true]
  by_cases empty : n = 0
  · rw [ite_eq_left empty, oeisPairedEndpointCoreQuery, ite_eq_left empty]
  · rw [ite_eq_right empty]

theorem a398207_literal_core_flag_selector (dagQuery : Nat → Bool → Nat) (n : Nat) :
    oeisNonisomorphicCfgSourceSelect dagQuery oeisPairedEndpointCoreQuery n true false false = some (A398207Native n) :=
  oeis_paired_endpoint_literal_core_flag_selector dagQuery n false

theorem a398256_literal_core_flag_selector (dagQuery : Nat → Bool → Nat) (n : Nat) :
    oeisNonisomorphicCfgSourceSelect dagQuery oeisPairedEndpointCoreQuery n true false true = some (A398256Native n) :=
  oeis_paired_endpoint_literal_core_flag_selector dagQuery n true

end ReducibleFlow.Formal


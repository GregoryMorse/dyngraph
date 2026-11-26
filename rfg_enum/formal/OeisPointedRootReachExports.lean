module
public import PointedRootReachSingletonCounts

@[expose] public section

/-! A396854 literal family and core/native/cache/table/offset interfaces.
The published family permits every self-loop and has a distinguished entry
reaching every vertex. Empty core query1 is separate from internal row0=0.
Actual _parts/_graph_ci/top-level standalone program ports remain separate. -/
namespace ReducibleFlow.Formal
variable {V : Type}

abbrev OeisPointedRootReachFamily (h : V) :=
  Quotient (rootedFamilySetoid h (fun E => sccSourceLoopFamily true E ∧ Flow E h))

noncomputable def oeisPointedRootReachFamilyListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (OeisPointedRootReachFamily h) :=
  rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily true E ∧ Flow E h)

theorem oeis_pointed_root_reach_literal_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨oeisPointedRootReachFamilyListing vertices h⟩ = entryReachOrbitCount vertices true := by
  rw [cardinality_from_listing _ (oeisPointedRootReachFamilyListing vertices h)]
  exact (entry_reach_whole_rooted_orbit_count vertices h true).symm

noncomputable def A396854EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisPointedRootReachFamilyListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

def oeisPointedRootReachCoreQuery (n : Nat) (loops : Bool) : Nat :=
  if n = 0 then 1 else ((pointedInitiallyNativeSeries loops n).getD n 0).toNat

def A396854Native (n : Nat) : Nat := oeisPointedRootReachCoreQuery n true

theorem a396854_whole_native_export (n : Nat) : A396854Native n = A396854EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold A396854Native oeisPointedRootReachCoreQuery
    rw [ite_eq_right (Nat.ne_of_gt (Nat.zero_lt_succ n)),
      pointed_initially_native_whole_orbit_getter true (n + 1) (n + 1) (Nat.lt_succ_self _), Int.toNat_natCast]
    exact (oeis_pointed_root_reach_literal_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem a396854_whole_arbitrary_frame_export (vertices : FiniteListing V) (h : V) :
    A396854Native vertices.elements.length = finiteCardinality ⟨oeisPointedRootReachFamilyListing vertices h⟩ := by
  have positive : 0 < vertices.elements.length := finite_listing_positive vertices h
  unfold A396854Native oeisPointedRootReachCoreQuery
  rw [ite_eq_right (Nat.ne_of_gt positive)]
  have counted := pointed_initially_native_whole_rooted_getter vertices h true vertices.elements.length (Nat.lt_succ_self _)
  rw [counted, Int.toNat_natCast]
  exact (cardinality_from_listing _ (oeisPointedRootReachFamilyListing vertices h)).symm

def A396854CachedQuery (requests : List (Nat × Bool)) (n : Nat) : Nat :=
  if n = 0 then 1 else ((pointedInitiallyCacheStep (pointedInitiallyCacheRun requests) n true).fst.getD n 0).toNat

theorem a396854_actual_cached_native_export (requests : List (Nat × Bool)) (n : Nat) :
    A396854CachedQuery requests n = A396854EntryNumber n := by
  rw [← a396854_whole_native_export]
  unfold A396854CachedQuery A396854Native oeisPointedRootReachCoreQuery
  by_cases empty : n = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty, pointed_initially_actual_cached_query,
      pointed_initially_native_whole_orbit_getter true n n (Nat.lt_succ_self _)]

def A396854PositiveNativeTable (bound : Nat) : List Nat :=
  let values := pointedInitiallyNativeSeries true bound
  List.ofFn (fun row : Fin bound => (values.getD (row.val + 1) 0).toNat)

theorem a396854_positive_native_table_length (bound : Nat) : (A396854PositiveNativeTable bound).length = bound := List.length_ofFn

theorem a396854_complete_positive_native_table_getter (bound n : Nat) (positive : 0 < n) (bounded : n ≤ bound) :
    (A396854PositiveNativeTable bound).getD (n - 1) 0 = A396854EntryNumber n := by
  have index : n - 1 < bound := by omega
  rw [← List.getElem_eq_getD (h := by rw [a396854_positive_native_table_length]; exact index)]
  unfold A396854PositiveNativeTable
  rw [List.getElem_ofFn]
  have restored : n - 1 + 1 = n := Nat.sub_add_cancel positive
  rw [restored, ← a396854_whole_native_export]
  unfold A396854Native oeisPointedRootReachCoreQuery
  rw [ite_eq_right (Nat.ne_of_gt positive), pointed_initially_native_whole_orbit_getter true bound n (by omega),
    pointed_initially_native_whole_orbit_getter true n n (Nat.lt_succ_self _)]

theorem a396854_literal_singleton_count : A396854EntryNumber 1 = 2 := by
  change finiteCardinality ⟨oeisPointedRootReachFamilyListing (finListing 1) ⟨0, by omega⟩⟩ = 2
  rw [cardinality_from_listing _ (oeisPointedRootReachFamilyListing (finListing 1) ⟨0, by omega⟩)]
  exact singleton_entry_reach_whole_loops_orbit_count (finListing 1) ⟨0, by omega⟩ (fun v => Fin.ext (by omega))

theorem a396854_offset_one : A396854Native 1 = 2 :=
  (a396854_whole_native_export 1).trans a396854_literal_singleton_count

theorem a396854_core_empty_query : A396854Native 0 = 1 := rfl

theorem a396854_internal_empty_row (bound : Nat) : (pointedInitiallyNativeSeries true bound).getD 0 0 = 0 :=
  pointed_initially_native_internal_empty true bound

def oeisPointedRootReachNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_cfgs_loops" then some (A396854PositiveNativeTable bound) else none

theorem a396854_literal_name_selector (bound : Nat) :
    oeisPointedRootReachNativeSequence "unlabeled_cfgs_loops" bound = some (A396854PositiveNativeTable bound) := by
  unfold oeisPointedRootReachNativeSequence
  rw [ite_eq_left rfl]

/-- Literal public control dispatch. Other branch evaluators are supplied;
only the rooted entry branch is certified here, with all flags fixed. -/
def oeisNonisomorphicCfgSourceSelect (dagQuery : Nat → Bool → Nat) (exitQuery : Nat → Bool → Nat)
    (n : Nat) (singleSink dag loops : Bool) : Option Nat :=
  if dag then
    if loops then none else some (if n = 0 then 1 else dagQuery n singleSink)
  else some (if n = 0 then 1 else if singleSink then exitQuery n loops else oeisPointedRootReachCoreQuery n loops)

def A396854CoreNativeQuery (n : Nat) : Nat := oeisPointedRootReachCoreQuery n true

theorem a396854_actual_core_native_export (n : Nat) : A396854CoreNativeQuery n = A396854EntryNumber n :=
  a396854_whole_native_export n

theorem a396854_literal_core_flag_selector (dagQuery : Nat → Bool → Nat) (exitQuery : Nat → Bool → Nat) (n : Nat) :
    oeisNonisomorphicCfgSourceSelect dagQuery exitQuery n false false true = some (A396854CoreNativeQuery n) := by
  unfold oeisNonisomorphicCfgSourceSelect A396854CoreNativeQuery
  simp only [Bool.false_eq_true, ite_false]
  by_cases empty : n = 0
  · rw [ite_eq_left empty, oeisPointedRootReachCoreQuery, ite_eq_left empty]
  · rw [ite_eq_right empty]

theorem a396854_wrong_dag_loops_rejected (dagQuery : Nat → Bool → Nat) (exitQuery : Nat → Bool → Nat)
    (n : Nat) (singleSink : Bool) : oeisNonisomorphicCfgSourceSelect dagQuery exitQuery n singleSink true true = none := rfl

theorem a396854_distinct_single_sink_selector (dagQuery : Nat → Bool → Nat) (exitQuery : Nat → Bool → Nat)
    (n : Nat) (positive : 0 < n) :
    oeisNonisomorphicCfgSourceSelect dagQuery exitQuery n true false true = some (exitQuery n true) := by
  unfold oeisNonisomorphicCfgSourceSelect
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [ite_eq_right (Nat.ne_of_gt positive)]

end ReducibleFlow.Formal


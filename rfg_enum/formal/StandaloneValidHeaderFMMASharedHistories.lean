module
public import StandaloneValidHeaderFMMASupport

@[expose] public section

/-! Actual A producer on the lossless shared FMM dictionary and arbitrary
subsequent histories. Reuse every accepted source operator/count/getter. -/
namespace ReducibleFlow.Formal
universe u

def standaloneValidHeaderFMMASharedQuery {Other : Type u} (s : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) :
    FiniteWeightedTable Nat × StandaloneValidHeaderFMMSharedCache Other :=
  let result := standaloneValidHeaderFMMAQuery s (standaloneValidHeaderFMMSharedProject cache)
  (result.1, standaloneValidHeaderFMMCacheAssemble
    (result.2.dag.map (fun entry => (entry.1.2, entry.2))) result.2.ssd (standaloneValidHeaderFMMCacheForeign cache))

theorem standalone_valid_header_fmm_A_shared_updated_project {Other : Type u} (s : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    standaloneValidHeaderFMMSharedProject (standaloneValidHeaderFMMASharedQuery s cache).2 =
      (standaloneValidHeaderFMMAQuery s (standaloneValidHeaderFMMSharedProject cache)).2 := by
  have result := standalone_valid_header_fmm_A_query_native s 0 _ valid.1
  exact standalone_valid_header_fmm_shared_project_assembled _ result.2 cache

theorem standalone_valid_header_fmm_A_shared_models {Other : Type u} (s j : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    ((standaloneValidHeaderFMMASharedQuery s cache).1.lookup j).getD 0 = (flatMarkedWholeDegreeShapeNative (s + 2) j : Int) ∧
      StandaloneValidHeaderFMMSharedCacheModels (standaloneValidHeaderFMMASharedQuery s cache).2 := by
  have result := standalone_valid_header_fmm_A_query_native s j _ valid.1
  refine ⟨standalone_valid_header_fmm_A_query_dictionary_native s j _ valid.1, ?_, ?_⟩
  · rw [standalone_valid_header_fmm_A_shared_updated_project s cache valid]
    exact result.2
  · exact standalone_valid_header_fmm_cache_assembled_typed _ _ cache

theorem standalone_valid_header_fmm_A_shared_preserves_foreign {Other : Type u} (s : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (key : String × Nat)
    (notDag : key.1 ≠ "d") (notSSD : key.1 ≠ "s") :
    (standaloneValidHeaderFMMASharedQuery s cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag, n⟩
  change (standaloneValidHeaderFMMCacheAssemble _ _ (standaloneValidHeaderFMMCacheForeign cache)).lookup (tag, n) = _
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append, List.lookup_append, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup, standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notDag, ite_eq_right notSSD,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim notDag notSSD), Option.none_or]

theorem standalone_valid_header_fmm_A_shared_support {Other : Type u} (s : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    ∀ entry ∈ (standaloneValidHeaderFMMASharedQuery s cache).1, entry.1 < s + 2 :=
  standalone_valid_header_fmm_A_query_support s _ valid.1

theorem standalone_valid_header_fmm_A_shared_WHOLE_original_items {Other : Type u} {V : Type v}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h) (s : Nat)
    (size : vertices.elements.length = s + 2) (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) (observe : Nat → Int) :
    weightedTableObservation (standaloneValidHeaderFMMASharedQuery s cache).1 observe =
      weightedTableObservation (flatMarkedWholeOriginalDegreeHistogram vertices h x) observe :=
  standalone_valid_header_fmm_A_query_WHOLE_original_items vertices different s size _ valid.1 observe

def standaloneValidHeaderFMMASharedHistory {Other : Type u} : List Nat → StandaloneValidHeaderFMMSharedCache Other →
    List (FiniteWeightedTable Nat) × StandaloneValidHeaderFMMSharedCache Other
  | [], cache => ([], cache)
  | s :: rest, cache =>
      let current := standaloneValidHeaderFMMASharedQuery s cache
      let later := standaloneValidHeaderFMMASharedHistory rest current.2
      (current.1 :: later.1, later.2)

theorem standalone_valid_header_fmm_A_shared_history_models {Other : Type u} (orders : List Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (valid : StandaloneValidHeaderFMMSharedCacheModels cache) (j : Nat) :
    ((standaloneValidHeaderFMMASharedHistory orders cache).1.map (fun table => (table.lookup j).getD 0)) =
      orders.map (fun s => (flatMarkedWholeDegreeShapeNative (s + 2) j : Int)) ∧
    StandaloneValidHeaderFMMSharedCacheModels (standaloneValidHeaderFMMASharedHistory orders cache).2 := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl, valid⟩
  | cons s rest ih =>
    have current := standalone_valid_header_fmm_A_shared_models s j cache valid
    have later := ih (standaloneValidHeaderFMMASharedQuery s cache).2 current.2
    constructor
    · change (((standaloneValidHeaderFMMASharedQuery s cache).1.lookup j).getD 0 ::
        (standaloneValidHeaderFMMASharedHistory rest (standaloneValidHeaderFMMASharedQuery s cache).2).1.map
          (fun table => (table.lookup j).getD 0)) = _
      rw [current.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_fmm_A_shared_history_foreign {Other : Type u} (orders : List Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (key : String × Nat)
    (notDag : key.1 ≠ "d") (notSSD : key.1 ≠ "s") :
    (standaloneValidHeaderFMMASharedHistory orders cache).2.lookup key = cache.lookup key := by
  induction orders generalizing cache with
  | nil => rfl
  | cons s rest ih =>
    change (standaloneValidHeaderFMMASharedHistory rest (standaloneValidHeaderFMMASharedQuery s cache).2).2.lookup key = _
    rw [ih]
    exact standalone_valid_header_fmm_A_shared_preserves_foreign s cache key notDag notSSD

theorem standalone_valid_header_fmm_A_shared_cold_models {Other : Type u} (s j : Nat) :
    ((standaloneValidHeaderFMMASharedQuery s ([] : StandaloneValidHeaderFMMSharedCache Other)).1.lookup j).getD 0 =
      (flatMarkedWholeDegreeShapeNative (s + 2) j : Int) ∧
    StandaloneValidHeaderFMMSharedCacheModels (standaloneValidHeaderFMMASharedQuery s ([] : StandaloneValidHeaderFMMSharedCache Other)).2 :=
  standalone_valid_header_fmm_A_shared_models s j [] standalone_valid_header_fmm_shared_cold_cache_models

end ReducibleFlow.Formal


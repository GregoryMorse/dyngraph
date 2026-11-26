module
public import StandaloneValidHeaderFMMSharedCache

@[expose] public section

/-! Reverse shared-cache adapter and all subsequent FL histories. Both namespace
views are recovered as ordered tables; the entire foreign dictionary is retained. -/
namespace ReducibleFlow.Formal
universe u

theorem standalone_valid_header_fmm_cache_view_append {Other : Type u} (tag : String)
    (first second : StandaloneValidHeaderFMMSharedCache Other) :
    standaloneValidHeaderFMMCacheView tag (first ++ second) =
      standaloneValidHeaderFMMCacheView tag first ++ standaloneValidHeaderFMMCacheView tag second := by
  induction first with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, payload⟩
    cases payload <;> simp [standaloneValidHeaderFMMCacheView, ih]
    split <;> simp_all

theorem standalone_valid_header_fmm_cache_view_encode {Other : Type u} (tag viewTag : String)
    (view : List (Nat × StandaloneEverywhereDAGTable)) :
    standaloneValidHeaderFMMCacheView viewTag (standaloneValidHeaderFMMCacheEncode (Other := Other) tag view) =
      if tag = viewTag then view else [] := by
  induction view with
  | nil => simp [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMCacheView]
  | cons entry rest ih =>
    simp only [standaloneValidHeaderFMMCacheEncode] at ih
    by_cases same : tag = viewTag
    · subst tag
      simp [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMCacheView, ih]
    · simp [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMCacheView, same, ih]

theorem standalone_valid_header_fmm_cache_view_absent {Other : Type u} (tag : String)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (absent : ∀ entry ∈ cache, entry.1.1 ≠ tag) :
    standaloneValidHeaderFMMCacheView tag cache = [] := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    have head := absent entry List.mem_cons_self
    have later := ih (fun item member => absent item (List.mem_cons.mpr (Or.inr member)))
    rcases entry with ⟨key, payload⟩
    cases payload <;> simp [standaloneValidHeaderFMMCacheView, head, later]

theorem standalone_valid_header_fmm_cache_foreign_tags {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) (entry : (String × Nat) × Sum StandaloneEverywhereDAGTable Other)
    (member : entry ∈ standaloneValidHeaderFMMCacheForeign cache) : entry.1.1 ≠ "d" ∧ entry.1.1 ≠ "s" := by
  have kept := (List.mem_filter.mp member).2
  simpa only [Bool.and_eq_true, bne_iff_ne] using kept

theorem standalone_valid_header_fmm_cache_assembled_views {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable)) (cache : StandaloneValidHeaderFMMSharedCache Other) :
    standaloneValidHeaderFMMCacheView "d"
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) = dag ∧
    standaloneValidHeaderFMMCacheView "s"
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) = ssd := by
  have dagAbsent := standalone_valid_header_fmm_cache_view_absent "d" (standaloneValidHeaderFMMCacheForeign cache)
    (fun entry member => (standalone_valid_header_fmm_cache_foreign_tags cache entry member).1)
  have ssdAbsent := standalone_valid_header_fmm_cache_view_absent "s" (standaloneValidHeaderFMMCacheForeign cache)
    (fun entry member => (standalone_valid_header_fmm_cache_foreign_tags cache entry member).2)
  simp [standaloneValidHeaderFMMCacheAssemble, standalone_valid_header_fmm_cache_view_append,
    standalone_valid_header_fmm_cache_view_encode, dagAbsent, ssdAbsent]

theorem standalone_valid_header_fmm_shared_project_assembled {Other : Type u}
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state)
    (cache : StandaloneValidHeaderFMMSharedCache Other) :
    standaloneValidHeaderFMMSharedProject
      (standaloneValidHeaderFMMCacheAssemble (state.dag.map (fun entry => (entry.1.2, entry.2)))
        state.ssd (standaloneValidHeaderFMMCacheForeign cache)) = state := by
  have views := standalone_valid_header_fmm_cache_assembled_views
    (state.dag.map (fun entry => (entry.1.2, entry.2))) state.ssd cache
  unfold standaloneValidHeaderFMMSharedProject
  rw [views.1, views.2]
  have dag : (state.dag.map (fun entry => (entry.1.2, entry.2))).map (fun entry => (("d", entry.1), entry.2)) =
      state.dag := by
    rw [List.map_map]
    have identity : state.dag.map (fun entry => (("d", entry.1.2), entry.2)) = state.dag.map id := by
      apply List.map_congr_left
      intro entry member
      have tag := (valid.1.1.2 entry member).1
      rcases entry with ⟨⟨name, n⟩, table⟩
      dsimp only at tag ⊢
      rw [tag]
      rfl
    simpa only [Function.comp_def, List.map_id] using identity
  rw [dag]

theorem standalone_valid_header_fmm_cache_assembled_typed {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable)) (cache : StandaloneValidHeaderFMMSharedCache Other) :
    StandaloneValidHeaderFMMCacheTagTyped "d"
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) ∧
    StandaloneValidHeaderFMMCacheTagTyped "s"
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) := by
  have typed : ∀ tag, tag = "d" ∨ tag = "s" → StandaloneValidHeaderFMMCacheTagTyped tag
      (standaloneValidHeaderFMMCacheAssemble dag ssd (standaloneValidHeaderFMMCacheForeign cache)) := by
    intro tag special entry member same
    rcases List.mem_append.mp member with encoded | foreign
    · rcases List.mem_append.mp encoded with first | second
      · obtain ⟨row, _, equal⟩ := List.mem_map.mp first
        subst entry
        exact ⟨row.2, rfl⟩
      · obtain ⟨row, _, equal⟩ := List.mem_map.mp second
        subst entry
        exact ⟨row.2, rfl⟩
    · have avoided := standalone_valid_header_fmm_cache_foreign_tags cache entry foreign
      rcases special with d | s
      · exact False.elim (avoided.1 (same.trans d))
      · exact False.elim (avoided.2 (same.trans s))
  exact ⟨typed "d" (Or.inl rfl), typed "s" (Or.inr rfl)⟩

def StandaloneValidHeaderFMMSharedCacheModels {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMSharedProject cache) ∧
    StandaloneValidHeaderFMMCacheTagTyped "d" cache ∧ StandaloneValidHeaderFMMCacheTagTyped "s" cache

theorem standalone_valid_header_fmm_shared_marked_updated_project {Other : Type u}
    (n : Nat) (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    standaloneValidHeaderFMMSharedProject (standaloneValidHeaderFMMSharedMarkedQuery n cache).2 =
      (standaloneValidHeaderFMMMarkedQuery n (standaloneValidHeaderFMMSharedProject cache)).2 := by
  have result := standalone_valid_header_fmm_marked_query_models n _ valid.1
  exact standalone_valid_header_fmm_shared_project_assembled _ result.2 cache

theorem standalone_valid_header_fmm_shared_marked_models {Other : Type u}
    (n : Nat) (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (standaloneValidHeaderFMMSharedMarkedQuery n cache).1 = flatMarkedWholeShapeNative n ∧
      StandaloneValidHeaderFMMSharedCacheModels (standaloneValidHeaderFMMSharedMarkedQuery n cache).2 := by
  have result := standalone_valid_header_fmm_marked_query_models n _ valid.1
  refine ⟨result.1, ?_, ?_⟩
  · rw [standalone_valid_header_fmm_shared_marked_updated_project n cache valid]
    exact result.2
  · exact standalone_valid_header_fmm_cache_assembled_typed _ _ cache

theorem standalone_valid_header_fmm_shared_cold_cache_models {Other : Type u} :
    StandaloneValidHeaderFMMSharedCacheModels ([] : StandaloneValidHeaderFMMSharedCache Other) :=
  ⟨standalone_valid_header_fmm_shared_empty_models,
    ⟨(fun entry member => by cases member), (fun entry member => by cases member)⟩⟩

def standaloneValidHeaderFMMSharedHistory {Other : Type u} : List Nat →
    StandaloneValidHeaderFMMSharedCache Other → List Nat × StandaloneValidHeaderFMMSharedCache Other
  | [], cache => ([], cache)
  | n :: rest, cache =>
      let current := standaloneValidHeaderFMMSharedMarkedQuery n cache
      let later := standaloneValidHeaderFMMSharedHistory rest current.2
      (current.1 :: later.1, later.2)

theorem standalone_valid_header_fmm_shared_history_models {Other : Type u} (orders : List Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (valid : StandaloneValidHeaderFMMSharedCacheModels cache) :
    (standaloneValidHeaderFMMSharedHistory orders cache).1 = orders.map flatMarkedWholeShapeNative ∧
      StandaloneValidHeaderFMMSharedCacheModels (standaloneValidHeaderFMMSharedHistory orders cache).2 := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl, valid⟩
  | cons n rest ih =>
    have current := standalone_valid_header_fmm_shared_marked_models n cache valid
    have later := ih (standaloneValidHeaderFMMSharedMarkedQuery n cache).2 current.2
    constructor
    · change (standaloneValidHeaderFMMSharedMarkedQuery n cache).1 ::
        (standaloneValidHeaderFMMSharedHistory rest (standaloneValidHeaderFMMSharedMarkedQuery n cache).2).1 = _
      rw [current.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_fmm_shared_history_preserves_foreign {Other : Type u}
    (orders : List Nat) (cache : StandaloneValidHeaderFMMSharedCache Other) (key : String × Nat)
    (notDag : key.1 ≠ "d") (notSSD : key.1 ≠ "s") :
    (standaloneValidHeaderFMMSharedHistory orders cache).2.lookup key = cache.lookup key := by
  induction orders generalizing cache with
  | nil => rfl
  | cons n rest ih =>
    change (standaloneValidHeaderFMMSharedHistory rest (standaloneValidHeaderFMMSharedMarkedQuery n cache).2).2.lookup key = _
    rw [ih]
    exact standalone_valid_header_fmm_shared_marked_preserves_foreign n cache key notDag notSSD

theorem standalone_valid_header_fmm_shared_cold_query_native {Other : Type u} (n : Nat) :
    (standaloneValidHeaderFMMSharedMarkedQuery n ([] : StandaloneValidHeaderFMMSharedCache Other)).1 =
      flatMarkedWholeShapeNative n :=
  (standalone_valid_header_fmm_shared_marked_models n [] standalone_valid_header_fmm_shared_cold_cache_models).1

theorem standalone_valid_header_fmm_shared_zero_one_dictionary {Other : Type u}
    (n : Nat) (boundary : n = 0 ∨ n = 1) (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedCacheModels cache) (key : String × Nat) :
    (standaloneValidHeaderFMMSharedMarkedQuery n cache).1 = 0 ∧
      (standaloneValidHeaderFMMSharedMarkedQuery n cache).2.lookup key = cache.lookup key := by
  have empty : standaloneValidHeaderFMMMarkedQuery n (standaloneValidHeaderFMMSharedProject cache) =
      (0, standaloneValidHeaderFMMSharedProject cache) := by
    rcases boundary with zero | one
    · rw [zero]; exact standalone_valid_header_fmm_marked_query_zero _
    · rw [one]; exact standalone_valid_header_fmm_marked_query_one _
  unfold standaloneValidHeaderFMMSharedMarkedQuery
  rw [empty]
  dsimp only
  constructor
  · rfl
  · have view : ((standaloneValidHeaderFMMSharedProject cache).dag.map (fun entry => (entry.1.2, entry.2))) =
        standaloneValidHeaderFMMCacheView "d" cache := by
      simp only [standaloneValidHeaderFMMSharedProject, List.map_map, Function.comp_def]
      change (standaloneValidHeaderFMMCacheView "d" cache).map id = _
      exact List.map_id _
    rw [view]
    exact standalone_valid_header_fmm_shared_dictionary_recovery cache valid.2.1 valid.2.2 key

end ReducibleFlow.Formal


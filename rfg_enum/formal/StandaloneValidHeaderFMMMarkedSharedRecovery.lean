module
public import StandaloneValidHeaderFMMMarkedSharedCache

@[expose] public section

/-! Lossless reverse m3/d/foreign cache representation. This joins the
actual projected memo to the heterogeneous shared dictionary. -/
namespace ReducibleFlow.Formal
universe u

def standaloneValidHeaderFMMMarkedEncode {Other : Type u}
    (view : List (Nat × StandaloneValidHeaderFMMMarkedTable)) : StandaloneValidHeaderFMMMarkedSharedCache Other :=
  view.map (fun entry => (("m3", entry.1), Sum.inr (Sum.inl entry.2)))

def standaloneValidHeaderFMMMarkedForeign {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : StandaloneValidHeaderFMMMarkedSharedCache Other :=
  cache.filter (fun entry => entry.1.1 != "d" && entry.1.1 != "m3")

def standaloneValidHeaderFMMMarkedAssemble {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable))
    (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (foreign : StandaloneValidHeaderFMMMarkedSharedCache Other) : StandaloneValidHeaderFMMMarkedSharedCache Other :=
  standaloneValidHeaderFMMCacheEncode "d" dag ++ standaloneValidHeaderFMMMarkedEncode marked ++ foreign

theorem standalone_valid_header_fmm_marked_view_append {Other : Type u}
    (first second : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView (first ++ second) =
      standaloneValidHeaderFMMMarkedCacheView first ++ standaloneValidHeaderFMMMarkedCacheView second := by
  induction first with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, payload⟩
    cases payload with
    | inl table => simp [standaloneValidHeaderFMMMarkedCacheView, ih]
    | inr payload =>
      cases payload with
      | inl table => by_cases hit : key.1 = "m3" <;> simp [standaloneValidHeaderFMMMarkedCacheView, ih, hit]
      | inr other => simp [standaloneValidHeaderFMMMarkedCacheView, ih]

theorem standalone_valid_header_fmm_marked_views_encode {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable))
    (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable)) :
    standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMCacheEncode (Other := Sum StandaloneValidHeaderFMMMarkedTable Other) "d" dag) = [] ∧
      standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMMarkedEncode (Other := Other) marked) = marked ∧
      standaloneValidHeaderFMMCacheView "d" (standaloneValidHeaderFMMMarkedEncode (Other := Other) marked) = [] := by
  constructor
  · induction dag with
    | nil => rfl
    | cons entry rest ih =>
      simp only [standaloneValidHeaderFMMCacheEncode] at ih
      simp [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMMarkedCacheView, ih]
  · induction marked with
    | nil => exact ⟨rfl, rfl⟩
    | cons entry rest ih =>
      simp only [standaloneValidHeaderFMMMarkedEncode] at ih
      simp [standaloneValidHeaderFMMMarkedEncode, standaloneValidHeaderFMMMarkedCacheView,
        standaloneValidHeaderFMMCacheView, ih]

theorem standalone_valid_header_fmm_marked_foreign_tags {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (entry : (String × Nat) ×
      Sum StandaloneEverywhereDAGTable (Sum StandaloneValidHeaderFMMMarkedTable Other))
    (member : entry ∈ standaloneValidHeaderFMMMarkedForeign cache) : entry.1.1 ≠ "d" ∧ entry.1.1 ≠ "m3" := by
  have kept := (List.mem_filter.mp member).2
  simpa only [Bool.and_eq_true, bne_iff_ne] using kept

theorem standalone_valid_header_fmm_marked_view_absent {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (absent : ∀ entry ∈ cache, entry.1.1 ≠ "m3") :
    standaloneValidHeaderFMMMarkedCacheView cache = [] := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    have head := absent entry List.mem_cons_self
    have later := ih (fun item member => absent item (List.mem_cons_of_mem entry member))
    rcases entry with ⟨key, payload⟩
    cases payload with
    | inl table => simp [standaloneValidHeaderFMMMarkedCacheView, later]
    | inr payload => cases payload <;> simp [standaloneValidHeaderFMMMarkedCacheView, head, later]

theorem standalone_valid_header_fmm_marked_assembled_views {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable)) (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMCacheView "d" (standaloneValidHeaderFMMMarkedAssemble dag marked
      (standaloneValidHeaderFMMMarkedForeign cache)) = dag ∧
    standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMMarkedAssemble dag marked
      (standaloneValidHeaderFMMMarkedForeign cache)) = marked := by
  have foreignD := standalone_valid_header_fmm_cache_view_absent "d" (standaloneValidHeaderFMMMarkedForeign cache)
    (fun entry member => (standalone_valid_header_fmm_marked_foreign_tags cache entry member).1)
  have foreignM := standalone_valid_header_fmm_marked_view_absent (standaloneValidHeaderFMMMarkedForeign cache)
    (fun entry member => (standalone_valid_header_fmm_marked_foreign_tags cache entry member).2)
  have enc := standalone_valid_header_fmm_marked_views_encode (Other := Other) dag marked
  simp only [standaloneValidHeaderFMMMarkedAssemble, standalone_valid_header_fmm_cache_view_append,
    standalone_valid_header_fmm_marked_view_append, standalone_valid_header_fmm_cache_view_encode,
    ite_true, enc.1, enc.2.1, enc.2.2, foreignD, foreignM, List.append_nil, List.nil_append]
  exact ⟨True.intro, True.intro⟩

theorem standalone_valid_header_fmm_marked_encode_lookup {Other : Type u}
    (view : List (Nat × StandaloneValidHeaderFMMMarkedTable)) (tag : String) (n : Nat) :
    (standaloneValidHeaderFMMMarkedEncode (Other := Other) view).lookup (tag, n) =
      if tag = "m3" then Option.map (fun table => Sum.inr (Sum.inl table)) (view.lookup n) else none := by
  induction view with
  | nil => simp [standaloneValidHeaderFMMMarkedEncode]
  | cons entry rest ih =>
    simp only [standaloneValidHeaderFMMMarkedEncode] at ih
    rcases entry with ⟨m, table⟩
    by_cases same : tag = "m3"
    · subst tag
      by_cases hit : n = m
      · subst n; simp [standaloneValidHeaderFMMMarkedEncode]
      · have miss : ("m3", n) ≠ ("m3", m) := by intro equal; exact hit (Prod.mk.inj equal).2
        simp [standaloneValidHeaderFMMMarkedEncode, List.lookup_cons,
          beq_eq_false_iff_ne.mpr hit, beq_eq_false_iff_ne.mpr miss, ih]
    · have miss : (tag, n) ≠ ("m3", m) := by intro equal; exact same (Prod.mk.inj equal).1
      simp [standaloneValidHeaderFMMMarkedEncode, List.lookup_cons, same,
        beq_eq_false_iff_ne.mpr miss, ih]

theorem standalone_valid_header_fmm_marked_foreign_lookup {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (tag : String) (n : Nat) :
    (standaloneValidHeaderFMMMarkedForeign cache).lookup (tag, n) =
      if tag = "d" ∨ tag = "m3" then none else cache.lookup (tag, n) := by
  induction cache with
  | nil => simp [standaloneValidHeaderFMMMarkedForeign]
  | cons entry rest ih =>
    simp only [standaloneValidHeaderFMMMarkedForeign] at ih
    rcases entry with ⟨⟨headTag, m⟩, payload⟩
    by_cases excluded : headTag = "d" ∨ headTag = "m3"
    · have filtered : (headTag != "d" && headTag != "m3") = false := by
        rcases excluded with d | s
        · simp [d]
        · simp [s]
      by_cases same : tag = headTag
      · subst tag
        simp [standaloneValidHeaderFMMMarkedForeign, filtered, ih, excluded]
      · have miss : (tag, n) ≠ (headTag, m) := by intro equal; exact same (Prod.mk.inj equal).1
        simp [standaloneValidHeaderFMMMarkedForeign, filtered, ih,
          List.lookup_cons, beq_eq_false_iff_ne.mpr miss]
    · have kept : (headTag != "d" && headTag != "m3") = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun d => excluded (Or.inl d), fun s => excluded (Or.inr s)⟩
      by_cases queryExcluded : tag = "d" ∨ tag = "m3"
      · have miss : (tag, n) ≠ (headTag, m) := by
          intro equal
          have same := (Prod.mk.inj equal).1
          rw [same] at queryExcluded
          exact excluded queryExcluded
        simp [standaloneValidHeaderFMMMarkedForeign, kept, ih, queryExcluded,
          List.lookup_cons, beq_eq_false_iff_ne.mpr miss]
      · simp [standaloneValidHeaderFMMMarkedForeign, kept, ih, queryExcluded, List.lookup_cons]

theorem standalone_valid_header_fmm_marked_shared_dictionary_recovery {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (dagTyped : StandaloneValidHeaderFMMCacheTagTyped "d" cache)
    (markedTyped : StandaloneValidHeaderFMMMarkedCacheTagTyped cache) (key : String × Nat) :
    (standaloneValidHeaderFMMMarkedAssemble (standaloneValidHeaderFMMCacheView "d" cache)
      (standaloneValidHeaderFMMMarkedCacheView cache) (standaloneValidHeaderFMMMarkedForeign cache)).lookup key =
      cache.lookup key := by
  rcases key with ⟨tag, n⟩
  unfold standaloneValidHeaderFMMMarkedAssemble
  rw [List.lookup_append, List.lookup_append,
    standalone_valid_header_fmm_cache_encode_lookup, standalone_valid_header_fmm_marked_encode_lookup,
    standalone_valid_header_fmm_marked_foreign_lookup]
  by_cases dag : tag = "d"
  · subst tag
    simpa using standalone_valid_header_fmm_cache_view_lookup "d" cache dagTyped n
  · by_cases ssd : tag = "m3"
    · subst tag
      simpa using standalone_valid_header_fmm_marked_cache_view_lookup cache markedTyped n
    · simp only [ite_eq_right dag, ite_eq_right ssd,
        ite_eq_right (show ¬ (tag = "d" ∨ tag = "m3") from fun hit => hit.elim dag ssd), Option.none_or]

theorem standalone_valid_header_fmm_marked_project_assembled {Other : Type u}
    (state : StandaloneValidHeaderFMMMarkedState) (valid : StandaloneValidHeaderFMMMarkedCacheModels state)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedSharedProject
      (standaloneValidHeaderFMMMarkedAssemble (state.dag.map (fun entry => (entry.1.2, entry.2)))
        state.marked (standaloneValidHeaderFMMMarkedForeign cache)) = state := by
  have views := standalone_valid_header_fmm_marked_assembled_views
    (state.dag.map (fun entry => (entry.1.2, entry.2))) state.marked cache
  unfold standaloneValidHeaderFMMMarkedSharedProject
  rw [views.1, views.2]
  have dag : (state.dag.map (fun entry => (entry.1.2, entry.2))).map (fun entry => (("d", entry.1), entry.2)) = state.dag := by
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

theorem standalone_valid_header_fmm_marked_assembled_typed {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable)) (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneValidHeaderFMMCacheTagTyped "d" (standaloneValidHeaderFMMMarkedAssemble dag marked
      (standaloneValidHeaderFMMMarkedForeign cache)) ∧
    StandaloneValidHeaderFMMMarkedCacheTagTyped (standaloneValidHeaderFMMMarkedAssemble dag marked
      (standaloneValidHeaderFMMMarkedForeign cache)) := by
  constructor
  · intro entry member same
    rcases List.mem_append.mp member with encoded | foreign
    · rcases List.mem_append.mp encoded with first | second
      · obtain ⟨row, _, equal⟩ := List.mem_map.mp first
        subst entry
        exact ⟨row.2, rfl⟩
      · obtain ⟨row, _, equal⟩ := List.mem_map.mp second
        subst entry
        simp at same
    · exact False.elim ((standalone_valid_header_fmm_marked_foreign_tags cache entry foreign).1 same)
  · intro entry member same
    rcases List.mem_append.mp member with encoded | foreign
    · rcases List.mem_append.mp encoded with first | second
      · obtain ⟨row, _, equal⟩ := List.mem_map.mp first
        subst entry
        simp at same
      · obtain ⟨row, _, equal⟩ := List.mem_map.mp second
        subst entry
        exact ⟨row.2, rfl⟩
    · exact False.elim ((standalone_valid_header_fmm_marked_foreign_tags cache entry foreign).2 same)

def StandaloneValidHeaderFMMSharedM3Models {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMMarkedCacheModels (standaloneValidHeaderFMMMarkedSharedProject cache) ∧
    StandaloneValidHeaderFMMCacheTagTyped "d" cache ∧ StandaloneValidHeaderFMMMarkedCacheTagTyped cache

def standaloneValidHeaderFMMSharedM3Query {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneValidHeaderFMMMarkedTable × StandaloneValidHeaderFMMMarkedSharedCache Other :=
  let query := standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)
  (query.1, standaloneValidHeaderFMMMarkedAssemble (query.2.dag.map (fun entry => (entry.1.2, entry.2)))
    query.2.marked (standaloneValidHeaderFMMMarkedForeign cache))

theorem standalone_valid_header_fmm_shared_m3_complete_models {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache) :
    StandaloneValidHeaderFMMMarkedStored (standaloneValidHeaderFMMSharedM3Query n cache).1 ∧
      StandaloneValidHeaderFMMMarkedCountModels n (standaloneValidHeaderFMMSharedM3Query n cache).1 ∧
      StandaloneValidHeaderFMMSharedM3Models (standaloneValidHeaderFMMSharedM3Query n cache).2 := by
  have native := standalone_valid_header_fmm_marked_source_query_models n
    (standaloneValidHeaderFMMMarkedSharedProject cache) valid.1
  have inverse := standalone_valid_header_fmm_marked_project_assembled
    (standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)).2 native.2.2 cache
  have typed := standalone_valid_header_fmm_marked_assembled_typed
    ((standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)).2.dag.map
      (fun entry => (entry.1.2, entry.2)))
    (standaloneValidHeaderFMMMarkedSourceQuery n (standaloneValidHeaderFMMMarkedSharedProject cache)).2.marked cache
  refine ⟨native.1, native.2.1, ?_, typed.1, typed.2⟩
  change StandaloneValidHeaderFMMMarkedCacheModels
    (standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMSharedM3Query n cache).2)
  unfold standaloneValidHeaderFMMSharedM3Query
  rw [inverse]
  exact native.2.2

theorem standalone_valid_header_fmm_shared_m3_literal_count {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (valid : StandaloneValidHeaderFMMSharedM3Models cache)
    (key : StandaloneValidHeaderFMMMarkedKey) :
    ((standaloneValidHeaderFMMSharedM3Query n cache).1.lookup key).getD 0 =
      (MarkedDAGSourceSinkNumber n key.1 key.2.1 key.2.2.1 key.2.2.2 : Int) :=
  standalone_valid_header_fmm_marked_source_literal_count n
    (standaloneValidHeaderFMMMarkedSharedProject cache) valid.1 key

theorem standalone_valid_header_fmm_marked_assembled_foreign {Other : Type u}
    (dag : List (Nat × StandaloneEverywhereDAGTable)) (marked : List (Nat × StandaloneValidHeaderFMMMarkedTable))
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMMarkedAssemble dag marked
      (standaloneValidHeaderFMMMarkedForeign cache)) = standaloneValidHeaderFMMMarkedForeign cache := by
  have dagExcluded (view : List (Nat × StandaloneEverywhereDAGTable)) :
      standaloneValidHeaderFMMMarkedForeign (Other := Other) (standaloneValidHeaderFMMCacheEncode "d" view) = [] := by
    induction view with
    | nil => rfl
    | cons entry rest ih =>
      simp only [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMMarkedForeign] at ih
      simp [standaloneValidHeaderFMMCacheEncode, standaloneValidHeaderFMMMarkedForeign, ih]
  have markedExcluded (view : List (Nat × StandaloneValidHeaderFMMMarkedTable)) :
      standaloneValidHeaderFMMMarkedForeign (Other := Other) (standaloneValidHeaderFMMMarkedEncode view) = [] := by
    induction view with
    | nil => rfl
    | cons entry rest ih =>
      simp only [standaloneValidHeaderFMMMarkedEncode, standaloneValidHeaderFMMMarkedForeign] at ih
      simp [standaloneValidHeaderFMMMarkedEncode, standaloneValidHeaderFMMMarkedForeign, ih]
  have again : standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMMarkedForeign cache) =
      standaloneValidHeaderFMMMarkedForeign cache := by
    simp [standaloneValidHeaderFMMMarkedForeign, List.filter_filter]
  unfold standaloneValidHeaderFMMMarkedAssemble standaloneValidHeaderFMMMarkedForeign
  rw [List.filter_append, List.filter_append]
  change standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMCacheEncode "d" dag) ++
    standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMMarkedEncode marked) ++
    standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMMarkedForeign cache) = _
  rw [dagExcluded, markedExcluded, again]
  rfl

theorem standalone_valid_header_fmm_shared_m3_foreign_preserved {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMSharedM3Query n cache).2 =
      standaloneValidHeaderFMMMarkedForeign cache := by
  exact standalone_valid_header_fmm_marked_assembled_foreign _ _ cache

theorem standalone_valid_header_fmm_shared_m3_empty_models {Other : Type u} :
    StandaloneValidHeaderFMMSharedM3Models (Other := Other) [] :=
  ⟨standalone_valid_header_fmm_marked_empty_cache_models,
    (fun _ member => by cases member), (fun _ member => by cases member)⟩

def standaloneValidHeaderFMMSharedM3History {Other : Type u} : List Nat →
    StandaloneValidHeaderFMMMarkedSharedCache Other →
    List (Nat × StandaloneValidHeaderFMMMarkedTable) × StandaloneValidHeaderFMMMarkedSharedCache Other
  | [], cache => ([], cache)
  | n :: rest, cache =>
    let query := standaloneValidHeaderFMMSharedM3Query n cache
    let later := standaloneValidHeaderFMMSharedM3History rest query.2
    ((n, query.1) :: later.1, later.2)

theorem standalone_valid_header_fmm_shared_m3_history_models {Other : Type u}
    (orders : List Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other)
    (valid : StandaloneValidHeaderFMMSharedM3Models cache) :
    ((standaloneValidHeaderFMMSharedM3History orders cache).1.map Prod.fst = orders) ∧
      (∀ entry ∈ (standaloneValidHeaderFMMSharedM3History orders cache).1,
        StandaloneValidHeaderFMMMarkedStored entry.2 ∧ StandaloneValidHeaderFMMMarkedCountModels entry.1 entry.2) ∧
      StandaloneValidHeaderFMMSharedM3Models (standaloneValidHeaderFMMSharedM3History orders cache).2 ∧
      standaloneValidHeaderFMMMarkedForeign (standaloneValidHeaderFMMSharedM3History orders cache).2 =
        standaloneValidHeaderFMMMarkedForeign cache := by
  induction orders generalizing cache with
  | nil => exact ⟨rfl, (fun _ member => by cases member), valid, rfl⟩
  | cons n rest ih =>
    have query := standalone_valid_header_fmm_shared_m3_complete_models n cache valid
    have later := ih (standaloneValidHeaderFMMSharedM3Query n cache).2 query.2.2
    simp only [standaloneValidHeaderFMMSharedM3History]
    refine ⟨?_, ?_, later.2.2.1, ?_⟩
    · simp only [List.map_cons, later.1]
    · intro entry member
      rcases List.mem_cons.mp member with same | old
      · subst entry
        exact ⟨query.1, query.2.1⟩
      · exact later.2.1 entry old
    · exact later.2.2.2.trans (standalone_valid_header_fmm_shared_m3_foreign_preserved n cache)

end ReducibleFlow.Formal


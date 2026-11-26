module
public import StandaloneValidHeaderFMMShellQueries

@[expose] public section

/-! Lossless d/s views of the actual heterogeneous _fmm_state dictionary.
Other payloads (including m3/sm3) are opaque and retained. This is cache
representation/lookup/write correspondence, not CPython certification. -/
namespace ReducibleFlow.Formal
universe u

abbrev StandaloneValidHeaderFMMSharedCache (Other : Type u) :=
  List ((String × Nat) × Sum StandaloneEverywhereDAGTable Other)

def standaloneValidHeaderFMMCacheView {Other : Type u} (tag : String) :
    StandaloneValidHeaderFMMSharedCache Other → List (Nat × StandaloneEverywhereDAGTable)
  | [] => []
  | (key, payload) :: rest =>
      match payload with
      | .inl table => if key.1 = tag then (key.2, table) :: standaloneValidHeaderFMMCacheView tag rest
        else standaloneValidHeaderFMMCacheView tag rest
      | .inr _ => standaloneValidHeaderFMMCacheView tag rest

def StandaloneValidHeaderFMMCacheTagTyped {Other : Type u} (tag : String)
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Prop :=
  ∀ entry ∈ cache, entry.1.1 = tag → ∃ table, entry.2 = Sum.inl table

def standaloneValidHeaderFMMSharedStore {Other : Type u} (tag : String) (n : Nat)
    (table : StandaloneEverywhereDAGTable) (cache : StandaloneValidHeaderFMMSharedCache Other) :
    StandaloneValidHeaderFMMSharedCache Other :=
  ((tag, n), Sum.inl table) :: cache.filter (fun entry => entry.1 != (tag, n))

theorem standalone_valid_header_fmm_cache_view_lookup {Other : Type u} (tag : String)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (typed : StandaloneValidHeaderFMMCacheTagTyped tag cache)
    (n : Nat) : Option.map Sum.inl ((standaloneValidHeaderFMMCacheView tag cache).lookup n) =
      cache.lookup (tag, n) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    have later : StandaloneValidHeaderFMMCacheTagTyped tag rest :=
      fun item member => typed item (List.mem_cons.mpr (Or.inr member))
    rcases entry with ⟨⟨headTag, m⟩, payload⟩
    by_cases same : headTag = tag
    · subst headTag
      obtain ⟨table, equal⟩ := typed ((tag, m), payload) List.mem_cons_self rfl
      cases equal
      by_cases hit : m = n
      · subst m
        simp [standaloneValidHeaderFMMCacheView]
      · have miss : (tag, m) ≠ (tag, n) := by intro equal; exact hit (Prod.mk.inj equal).2
        simp [standaloneValidHeaderFMMCacheView, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hit), beq_eq_false_iff_ne.mpr (Ne.symm miss), ih later]
    · have miss : (headTag, m) ≠ (tag, n) := by intro equal; exact same (Prod.mk.inj equal).1
      cases payload <;> simp [standaloneValidHeaderFMMCacheView, same, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm miss), ih later]

theorem standalone_valid_header_fmm_cache_view_filter {Other : Type u} (viewTag writeTag : String)
    (n : Nat) (cache : StandaloneValidHeaderFMMSharedCache Other) :
    standaloneValidHeaderFMMCacheView viewTag (cache.filter (fun entry => entry.1 != (writeTag, n))) =
      (standaloneValidHeaderFMMCacheView viewTag cache).filter
        (fun entry => (viewTag, entry.1) != (writeTag, n)) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨⟨tag, m⟩, payload⟩
    by_cases same : tag = viewTag
    · subst tag
      cases payload <;> by_cases hit : (viewTag, m) = (writeTag, n) <;>
        simp [standaloneValidHeaderFMMCacheView, hit, ih]
    · cases payload <;> by_cases hit : (tag, m) = (writeTag, n) <;>
        simp [standaloneValidHeaderFMMCacheView, same, hit, ih]

theorem standalone_valid_header_fmm_cache_view_store {Other : Type u} (viewTag writeTag : String)
    (n : Nat) (table : StandaloneEverywhereDAGTable) (cache : StandaloneValidHeaderFMMSharedCache Other) :
    standaloneValidHeaderFMMCacheView viewTag (standaloneValidHeaderFMMSharedStore writeTag n table cache) =
      if writeTag = viewTag then (n, table) ::
        (standaloneValidHeaderFMMCacheView viewTag cache).filter (fun entry => entry.1 != n)
      else standaloneValidHeaderFMMCacheView viewTag cache := by
  unfold standaloneValidHeaderFMMSharedStore
  rw [standaloneValidHeaderFMMCacheView, standalone_valid_header_fmm_cache_view_filter]
  by_cases same : writeTag = viewTag
  · subst writeTag
    have predicate : (fun entry : Nat × StandaloneEverywhereDAGTable => (viewTag, entry.1) != (viewTag, n)) =
        (fun entry => entry.1 != n) := by
      funext entry
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, Ne, Prod.mk.injEq, true_and]
    simp only [ite_true, predicate]
  · have all : ∀ entry : Nat × StandaloneEverywhereDAGTable, ((viewTag, entry.1) != (writeTag, n)) = true := by
      intro entry
      have miss : (viewTag, entry.1) ≠ (writeTag, n) := by
        intro equal; exact same (Prod.mk.inj equal).1.symm
      exact bne_iff_ne.mpr miss
    simp only [ite_eq_right same]
    exact List.filter_eq_self.mpr (fun entry _ => all entry)

theorem standalone_valid_header_fmm_shared_store_other_lookup {Other : Type u}
    (tag : String) (n : Nat) (table : StandaloneEverywhereDAGTable)
    (cache : StandaloneValidHeaderFMMSharedCache Other) (key : String × Nat)
    (different : key ≠ (tag, n)) :
    (standaloneValidHeaderFMMSharedStore tag n table cache).lookup key = cache.lookup key := by
  unfold standaloneValidHeaderFMMSharedStore
  have filtered : (cache.filter (fun entry => entry.1 != (tag, n))).lookup key = cache.lookup key := by
    induction cache with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryKey, payload⟩
      by_cases removed : entryKey = (tag, n)
      · simp [removed, List.lookup_cons, beq_eq_false_iff_ne.mpr different, ih]
      · simp [removed, List.lookup_cons, ih]
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different, filtered]

theorem standalone_valid_header_fmm_shared_store_written_lookup {Other : Type u}
    (tag : String) (n : Nat) (table : StandaloneEverywhereDAGTable)
    (cache : StandaloneValidHeaderFMMSharedCache Other) :
    (standaloneValidHeaderFMMSharedStore tag n table cache).lookup (tag, n) = some (Sum.inl table) := by
  simp [standaloneValidHeaderFMMSharedStore]

def standaloneValidHeaderFMMCacheEncode {Other : Type u} (tag : String)
    (view : List (Nat × StandaloneEverywhereDAGTable)) : StandaloneValidHeaderFMMSharedCache Other :=
  view.map (fun entry => ((tag, entry.1), Sum.inl entry.2))

def standaloneValidHeaderFMMCacheForeign {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) : StandaloneValidHeaderFMMSharedCache Other :=
  cache.filter (fun entry => entry.1.1 != "d" && entry.1.1 != "s")

def standaloneValidHeaderFMMCacheAssemble {Other : Type u}
    (dag ssd : List (Nat × StandaloneEverywhereDAGTable))
    (foreign : StandaloneValidHeaderFMMSharedCache Other) : StandaloneValidHeaderFMMSharedCache Other :=
  standaloneValidHeaderFMMCacheEncode "d" dag ++ standaloneValidHeaderFMMCacheEncode "s" ssd ++ foreign

theorem standalone_valid_header_fmm_cache_encode_lookup {Other : Type u} (tag queryTag : String)
    (view : List (Nat × StandaloneEverywhereDAGTable)) (n : Nat) :
    (standaloneValidHeaderFMMCacheEncode (Other := Other) tag view).lookup (queryTag, n) =
      if queryTag = tag then Option.map Sum.inl (view.lookup n) else none := by
  induction view with
  | nil => simp [standaloneValidHeaderFMMCacheEncode]
  | cons entry rest ih =>
    simp only [standaloneValidHeaderFMMCacheEncode] at ih
    rcases entry with ⟨m, table⟩
    by_cases same : queryTag = tag
    · subst queryTag
      by_cases hit : n = m
      · subst n; simp [standaloneValidHeaderFMMCacheEncode]
      · have miss : (tag, n) ≠ (tag, m) := by intro equal; exact hit (Prod.mk.inj equal).2
        simp [standaloneValidHeaderFMMCacheEncode, List.lookup_cons,
          beq_eq_false_iff_ne.mpr hit, beq_eq_false_iff_ne.mpr miss, ih]
    · have miss : (queryTag, n) ≠ (tag, m) := by intro equal; exact same (Prod.mk.inj equal).1
      simp [standaloneValidHeaderFMMCacheEncode, List.lookup_cons, same,
        beq_eq_false_iff_ne.mpr miss, ih]

theorem standalone_valid_header_fmm_cache_foreign_lookup {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) (tag : String) (n : Nat) :
    (standaloneValidHeaderFMMCacheForeign cache).lookup (tag, n) =
      if tag = "d" ∨ tag = "s" then none else cache.lookup (tag, n) := by
  induction cache with
  | nil => simp [standaloneValidHeaderFMMCacheForeign]
  | cons entry rest ih =>
    simp only [standaloneValidHeaderFMMCacheForeign] at ih
    rcases entry with ⟨⟨headTag, m⟩, payload⟩
    by_cases excluded : headTag = "d" ∨ headTag = "s"
    · have filtered : (headTag != "d" && headTag != "s") = false := by
        rcases excluded with d | s
        · simp [d]
        · simp [s]
      by_cases same : tag = headTag
      · subst tag
        simp [standaloneValidHeaderFMMCacheForeign, filtered, ih, excluded]
      · have miss : (tag, n) ≠ (headTag, m) := by intro equal; exact same (Prod.mk.inj equal).1
        simp [standaloneValidHeaderFMMCacheForeign, filtered, ih,
          List.lookup_cons, beq_eq_false_iff_ne.mpr miss]
    · have kept : (headTag != "d" && headTag != "s") = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun d => excluded (Or.inl d), fun s => excluded (Or.inr s)⟩
      by_cases queryExcluded : tag = "d" ∨ tag = "s"
      · have miss : (tag, n) ≠ (headTag, m) := by
          intro equal
          have same := (Prod.mk.inj equal).1
          rw [same] at queryExcluded
          exact excluded queryExcluded
        simp [standaloneValidHeaderFMMCacheForeign, kept, ih, queryExcluded,
          List.lookup_cons, beq_eq_false_iff_ne.mpr miss]
      · simp [standaloneValidHeaderFMMCacheForeign, kept, ih, queryExcluded, List.lookup_cons]

theorem standalone_valid_header_fmm_shared_dictionary_recovery {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (dagTyped : StandaloneValidHeaderFMMCacheTagTyped "d" cache)
    (ssdTyped : StandaloneValidHeaderFMMCacheTagTyped "s" cache) (key : String × Nat) :
    (standaloneValidHeaderFMMCacheAssemble (standaloneValidHeaderFMMCacheView "d" cache)
      (standaloneValidHeaderFMMCacheView "s" cache) (standaloneValidHeaderFMMCacheForeign cache)).lookup key =
      cache.lookup key := by
  rcases key with ⟨tag, n⟩
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append, List.lookup_append,
    standalone_valid_header_fmm_cache_encode_lookup, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_foreign_lookup]
  by_cases dag : tag = "d"
  · subst tag
    simpa using standalone_valid_header_fmm_cache_view_lookup "d" cache dagTyped n
  · by_cases ssd : tag = "s"
    · subst tag
      simpa using standalone_valid_header_fmm_cache_view_lookup "s" cache ssdTyped n
    · simp only [ite_eq_right dag, ite_eq_right ssd,
        ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim dag ssd), Option.none_or]

def standaloneValidHeaderFMMSharedProject {Other : Type u}
    (cache : StandaloneValidHeaderFMMSharedCache Other) : StandaloneValidHeaderFMMSSDState :=
  ⟨(standaloneValidHeaderFMMCacheView "d" cache).map (fun entry => (("d", entry.1), entry.2)),
    standaloneValidHeaderFMMCacheView "s" cache⟩

def standaloneValidHeaderFMMSharedMarkedQuery {Other : Type u} (n : Nat)
    (cache : StandaloneValidHeaderFMMSharedCache Other) : Nat × StandaloneValidHeaderFMMSharedCache Other :=
  let result := standaloneValidHeaderFMMMarkedQuery n (standaloneValidHeaderFMMSharedProject cache)
  (result.1, standaloneValidHeaderFMMCacheAssemble
    (result.2.dag.map (fun entry => (entry.1.2, entry.2))) result.2.ssd
      (standaloneValidHeaderFMMCacheForeign cache))

theorem standalone_valid_header_fmm_shared_marked_WHOLE_original_count {Other : Type u} {V : Type v}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (cache : StandaloneValidHeaderFMMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMSharedProject cache)) :
    (standaloneValidHeaderFMMSharedMarkedQuery vertices.elements.length cache).1 =
      finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ :=
  standalone_valid_header_fmm_marked_query_WHOLE_original_count vertices different _ valid

theorem standalone_valid_header_fmm_shared_marked_preserves_foreign {Other : Type u}
    (n : Nat) (cache : StandaloneValidHeaderFMMSharedCache Other) (key : String × Nat)
    (notDag : key.1 ≠ "d") (notSSD : key.1 ≠ "s") :
    (standaloneValidHeaderFMMSharedMarkedQuery n cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag, m⟩
  change (standaloneValidHeaderFMMCacheAssemble _ _ (standaloneValidHeaderFMMCacheForeign cache)).lookup (tag, m) = _
  unfold standaloneValidHeaderFMMCacheAssemble
  rw [List.lookup_append, List.lookup_append, standalone_valid_header_fmm_cache_encode_lookup,
    standalone_valid_header_fmm_cache_encode_lookup, standalone_valid_header_fmm_cache_foreign_lookup]
  simp only [ite_eq_right notDag, ite_eq_right notSSD,
    ite_eq_right (show ¬ (tag = "d" ∨ tag = "s") from fun hit => hit.elim notDag notSSD), Option.none_or]

theorem standalone_valid_header_fmm_shared_empty_models {Other : Type u} :
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMSharedProject ([] : StandaloneValidHeaderFMMSharedCache Other)) :=
  standalone_valid_header_fmm_ssd_empty_cache_models

end ReducibleFlow.Formal


module
public import StandaloneValidHeaderFMMMarkedMemo
public import StandaloneValidHeaderFMMSharedHistories

@[expose] public section

/-! Exact m3/d namespace read/write views of the actual heterogeneous cache.
All non-d/m3 payloads are opaque. Projected memo execution is already proved. -/
namespace ReducibleFlow.Formal
universe u

abbrev StandaloneValidHeaderFMMMarkedSharedCache (Other : Type u) :=
  StandaloneValidHeaderFMMSharedCache (Sum StandaloneValidHeaderFMMMarkedTable Other)

def standaloneValidHeaderFMMMarkedCacheView {Other : Type u} :
    StandaloneValidHeaderFMMMarkedSharedCache Other → List (Nat × StandaloneValidHeaderFMMMarkedTable)
  | [] => []
  | (key, payload) :: rest =>
    match payload with
    | .inr (.inl table) => if key.1 = "m3" then (key.2, table) :: standaloneValidHeaderFMMMarkedCacheView rest
      else standaloneValidHeaderFMMMarkedCacheView rest
    | _ => standaloneValidHeaderFMMMarkedCacheView rest

def StandaloneValidHeaderFMMMarkedCacheTagTyped {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : Prop :=
  ∀ entry ∈ cache, entry.1.1 = "m3" → ∃ table, entry.2 = Sum.inr (Sum.inl table)

def standaloneValidHeaderFMMMarkedSharedStore {Other : Type u} (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    StandaloneValidHeaderFMMMarkedSharedCache Other :=
  (("m3", n), Sum.inr (Sum.inl table)) :: cache.filter (fun entry => entry.1 != ("m3", n))

theorem standalone_valid_header_fmm_marked_cache_view_lookup {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (typed : StandaloneValidHeaderFMMMarkedCacheTagTyped cache)
    (n : Nat) : Option.map (fun table => Sum.inr (Sum.inl table))
      ((standaloneValidHeaderFMMMarkedCacheView cache).lookup n) = cache.lookup ("m3", n) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    have later : StandaloneValidHeaderFMMMarkedCacheTagTyped rest :=
      fun item member => typed item (List.mem_cons_of_mem entry member)
    rcases entry with ⟨⟨tag, m⟩, payload⟩
    by_cases same : tag = "m3"
    · subst tag
      obtain ⟨table, equal⟩ := typed (("m3", m), payload) List.mem_cons_self rfl
      cases equal
      by_cases hit : m = n
      · subst m
        simp [standaloneValidHeaderFMMMarkedCacheView]
      · have miss : ("m3", m) ≠ ("m3", n) := by intro equal; exact hit (Prod.mk.inj equal).2
        simp [standaloneValidHeaderFMMMarkedCacheView, List.lookup_cons,
          beq_eq_false_iff_ne.mpr (Ne.symm hit), beq_eq_false_iff_ne.mpr (Ne.symm miss), ih later]
    · have miss : (tag, m) ≠ ("m3", n) := by intro equal; exact same (Prod.mk.inj equal).1
      cases payload with
      | inl table => simp [standaloneValidHeaderFMMMarkedCacheView, List.lookup_cons,
          beq_eq_false_iff_ne.mpr (Ne.symm miss), ih later]
      | inr payload => cases payload <;> simp [standaloneValidHeaderFMMMarkedCacheView, same,
          List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm miss), ih later]

theorem standalone_valid_header_fmm_marked_cache_view_filter {Other : Type u}
    (writeTag : String) (n : Nat) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView (cache.filter (fun entry => entry.1 != (writeTag, n))) =
      (standaloneValidHeaderFMMMarkedCacheView cache).filter (fun entry => ("m3", entry.1) != (writeTag, n)) := by
  induction cache with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨⟨tag, m⟩, payload⟩
    by_cases same : tag = "m3"
    · subst tag
      cases payload with
      | inl table => by_cases hit : ("m3", m) = (writeTag, n) <;>
          simp [standaloneValidHeaderFMMMarkedCacheView, hit, ih]
      | inr payload => cases payload <;> by_cases hit : ("m3", m) = (writeTag, n) <;>
          simp [standaloneValidHeaderFMMMarkedCacheView, hit, ih]
    · cases payload with
      | inl table => by_cases hit : (tag, m) = (writeTag, n) <;>
          simp [standaloneValidHeaderFMMMarkedCacheView, hit, ih]
      | inr payload => cases payload <;> by_cases hit : (tag, m) = (writeTag, n) <;>
          simp [standaloneValidHeaderFMMMarkedCacheView, same, hit, ih]

theorem standalone_valid_header_fmm_marked_cache_view_store {Other : Type u} (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMMarkedSharedStore n table cache) =
      (n, table) :: (standaloneValidHeaderFMMMarkedCacheView cache).filter (fun entry => entry.1 != n) := by
  unfold standaloneValidHeaderFMMMarkedSharedStore
  simp only [standaloneValidHeaderFMMMarkedCacheView, ite_true]
  rw [standalone_valid_header_fmm_marked_cache_view_filter]
  have predicate : (fun entry : Nat × StandaloneValidHeaderFMMMarkedTable =>
      ("m3", entry.1) != ("m3", n)) = (fun entry => entry.1 != n) := by
    funext entry
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne, Ne, Prod.mk.injEq, true_and]
  rw [predicate]

theorem standalone_valid_header_fmm_marked_store_preserves_d_view {Other : Type u} (n : Nat)
    (table : StandaloneValidHeaderFMMMarkedTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMCacheView "d" (standaloneValidHeaderFMMMarkedSharedStore n table cache) =
      standaloneValidHeaderFMMCacheView "d" cache := by
  unfold standaloneValidHeaderFMMMarkedSharedStore
  simp only [standaloneValidHeaderFMMCacheView]
  rw [standalone_valid_header_fmm_cache_view_filter]
  apply List.filter_eq_self.mpr
  intro entry _
  simp

theorem standalone_valid_header_fmm_d_store_preserves_marked_view {Other : Type u} (n : Nat)
    (table : StandaloneEverywhereDAGTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMSharedStore "d" n table cache) =
      standaloneValidHeaderFMMMarkedCacheView cache := by
  unfold standaloneValidHeaderFMMSharedStore
  simp only [standaloneValidHeaderFMMMarkedCacheView]
  rw [standalone_valid_header_fmm_marked_cache_view_filter]
  apply List.filter_eq_self.mpr
  intro entry _
  simp

theorem standalone_valid_header_fmm_marked_shared_store_other_lookup {Other : Type u}
    (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable)
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) (key : String × Nat)
    (different : key ≠ ("m3", n)) :
    (standaloneValidHeaderFMMMarkedSharedStore n table cache).lookup key = cache.lookup key := by
  unfold standaloneValidHeaderFMMMarkedSharedStore
  have filtered : (cache.filter (fun entry => entry.1 != ("m3", n))).lookup key = cache.lookup key := by
    induction cache with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryKey, payload⟩
      by_cases removed : entryKey = ("m3", n)
      · simp [removed, List.lookup_cons, beq_eq_false_iff_ne.mpr different, ih]
      · simp [removed, List.lookup_cons, ih]
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr different, filtered]

theorem standalone_valid_header_fmm_marked_shared_store_written_lookup {Other : Type u}
    (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    (standaloneValidHeaderFMMMarkedSharedStore n table cache).lookup ("m3", n) =
      some (Sum.inr (Sum.inl table)) := by simp [standaloneValidHeaderFMMMarkedSharedStore]

def standaloneValidHeaderFMMMarkedSharedProject {Other : Type u}
    (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) : StandaloneValidHeaderFMMMarkedState :=
  ⟨(standaloneValidHeaderFMMCacheView "d" cache).map (fun entry => (("d", entry.1), entry.2)),
    standaloneValidHeaderFMMMarkedCacheView cache⟩

theorem standalone_valid_header_fmm_marked_shared_store_project {Other : Type u}
    (n : Nat) (table : StandaloneValidHeaderFMMMarkedTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMMarkedSharedStore n table cache) =
      standaloneValidHeaderFMMMarkedStore n table (standaloneValidHeaderFMMMarkedSharedProject cache) := by
  unfold standaloneValidHeaderFMMMarkedSharedProject standaloneValidHeaderFMMMarkedStore
  rw [standalone_valid_header_fmm_marked_store_preserves_d_view,
    standalone_valid_header_fmm_marked_cache_view_store]

theorem standalone_valid_header_fmm_d_shared_store_project {Other : Type u}
    (n : Nat) (table : StandaloneEverywhereDAGTable) (cache : StandaloneValidHeaderFMMMarkedSharedCache Other) :
    standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMSharedStore "d" n table cache) =
      ⟨standaloneEverywhereDAGStore n table (standaloneValidHeaderFMMMarkedSharedProject cache).dag,
        (standaloneValidHeaderFMMMarkedSharedProject cache).marked⟩ := by
  have commute (view : List (Nat × StandaloneEverywhereDAGTable)) :
      ((view.filter (fun entry => entry.1 != n)).map (fun entry => (("d", entry.1), entry.2))) =
        (view.map (fun entry => (("d", entry.1), entry.2))).filter (fun entry => entry.1 != ("d", n)) := by
    induction view with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨m, value⟩
      by_cases hit : m = n
      · simp [hit, ih]
      · have miss : ("d", m) ≠ ("d", n) := by intro equal; exact hit (Prod.mk.inj equal).2
        simp [hit, miss, ih]
  unfold standaloneValidHeaderFMMMarkedSharedProject standaloneEverywhereDAGStore
  rw [standalone_valid_header_fmm_d_store_preserves_marked_view,
    standalone_valid_header_fmm_cache_view_store]
  simp only [ite_true, List.map_cons]
  rw [commute]

end ReducibleFlow.Formal


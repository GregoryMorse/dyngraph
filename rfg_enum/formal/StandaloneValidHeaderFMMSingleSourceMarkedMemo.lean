module
public import StandaloneValidHeaderFMMSingleSourceMarkedDictionary

@[expose] public section

/-! Actual sm3 hit-before-body/store-after-m3 memo in the common dictionary.
The proved source domain here is positive n; signed n=0 child keys remain open. -/
namespace ReducibleFlow.Formal
open Classical

abbrev StandaloneValidHeaderFMMSMSharedCache (Other : Type) :=
  StandaloneValidHeaderFMMMarkedSharedCache (Sum StandaloneValidHeaderFMMSingleSourceMarkedTable Other)

def StandaloneValidHeaderFMMSMTableModels (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) : Prop :=
  (table.map Prod.fst).Nodup ∧
    (∀ observe, weightedTableObservation table observe = standaloneValidHeaderFMMSingleSourceMarkedCountObservation n observe) ∧
    ∀ d l e o hit only, standaloneCfgDictionaryRead table (d,l,e,hit,o,only) =
      (MarkedSingleSourceNumber n d l e hit o only : Int)

def StandaloneValidHeaderFMMSMCacheModels {Other : Type} (cache : StandaloneValidHeaderFMMSMSharedCache Other) : Prop :=
  StandaloneValidHeaderFMMJointCacheModels cache ∧
    ∀ n payload, cache.lookup ("sm3",n) = some payload → ∃ table,
      payload = Sum.inr (Sum.inr (Sum.inl table)) ∧ StandaloneValidHeaderFMMSMTableModels n table

def standaloneValidHeaderFMMSMStore {Other : Type} (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) : StandaloneValidHeaderFMMSMSharedCache Other :=
  (("sm3",n),Sum.inr (Sum.inr (Sum.inl table))) :: cache.filter (fun entry => entry.1 != ("sm3",n))

public theorem sm3StoreOtherLookup {Other : Type} (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat) (different : key ≠ ("sm3",n)) :
    (standaloneValidHeaderFMMSMStore n table cache).lookup key = cache.lookup key := by
  have filtered : (cache.filter (fun entry => entry.1 != ("sm3",n))).lookup key = cache.lookup key := by
    induction cache with
    | nil => rfl
    | cons entry rest ih =>
      rcases entry with ⟨entryKey,payload⟩
      by_cases removed : entryKey = ("sm3",n)
      · simp [removed, List.lookup_cons, beq_eq_false_iff_ne.mpr different, ih]
      · simp [removed, List.lookup_cons, ih]
  simp [standaloneValidHeaderFMMSMStore, List.lookup_cons, beq_eq_false_iff_ne.mpr different, filtered]

public theorem sm3StoreLowerViews {Other : Type} (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    standaloneValidHeaderFMMSharedProject (standaloneValidHeaderFMMSMStore n table cache) = standaloneValidHeaderFMMSharedProject cache ∧
    standaloneValidHeaderFMMMarkedSharedProject (standaloneValidHeaderFMMSMStore n table cache) = standaloneValidHeaderFMMMarkedSharedProject cache := by
  have view (tag : String) (different : tag ≠ "sm3") :
      standaloneValidHeaderFMMCacheView tag (standaloneValidHeaderFMMSMStore n table cache) =
        standaloneValidHeaderFMMCacheView tag cache := by
    unfold standaloneValidHeaderFMMSMStore
    simp only [standaloneValidHeaderFMMCacheView]
    rw [standalone_valid_header_fmm_cache_view_filter]
    apply List.filter_eq_self.mpr
    intro entry _
    apply bne_iff_ne.mpr
    intro same
    exact different (Prod.mk.inj same).1
  have marked : standaloneValidHeaderFMMMarkedCacheView (standaloneValidHeaderFMMSMStore n table cache) =
      standaloneValidHeaderFMMMarkedCacheView cache := by
    unfold standaloneValidHeaderFMMSMStore
    simp only [standaloneValidHeaderFMMMarkedCacheView]
    rw [standalone_valid_header_fmm_marked_cache_view_filter]
    apply List.filter_eq_self.mpr
    intro entry _
    simp
  constructor
  · unfold standaloneValidHeaderFMMSharedProject
    rw [view "d" (by decide), view "s" (by decide)]
  · unfold standaloneValidHeaderFMMMarkedSharedProject
    rw [view "d" (by decide), marked]

public theorem sm3StoreJointModels {Other : Type} (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMJointCacheModels cache) :
    StandaloneValidHeaderFMMJointCacheModels (standaloneValidHeaderFMMSMStore n table cache) := by
  have views := sm3StoreLowerViews n table cache
  have typed (tag : String) (different : tag ≠ "sm3") (old : StandaloneValidHeaderFMMCacheTagTyped tag cache) :
      StandaloneValidHeaderFMMCacheTagTyped tag (standaloneValidHeaderFMMSMStore n table cache) := by
    intro entry member atTag
    rcases List.mem_cons.mp member with written | previous
    · cases written
      exact False.elim (different atTag.symm)
    · exact old entry (List.mem_filter.mp previous).1 atTag
  have markedTyped : StandaloneValidHeaderFMMMarkedCacheTagTyped (standaloneValidHeaderFMMSMStore n table cache) := by
    intro entry member atTag
    rcases List.mem_cons.mp member with written | previous
    · cases written
      simp at atTag
    · exact valid.2.2.2 entry (List.mem_filter.mp previous).1 atTag
  refine ⟨⟨?_, typed "d" (by decide) valid.1.2.1, typed "s" (by decide) valid.1.2.2⟩,
    ⟨?_, typed "d" (by decide) valid.2.2.1, markedTyped⟩⟩
  · rw [views.1]; exact valid.1.1
  · rw [views.2]; exact valid.2.1

public theorem sm3StoreModels {Other : Type} (n : Nat) (table : StandaloneValidHeaderFMMSingleSourceMarkedTable)
    (tableValid : StandaloneValidHeaderFMMSMTableModels n table) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSMStore n table cache) := by
  refine ⟨sm3StoreJointModels n table cache valid.1, ?_⟩
  intro m payload hit
  by_cases same : m = n
  · subst m
    have written : (standaloneValidHeaderFMMSMStore n table cache).lookup ("sm3",n) =
        some (Sum.inr (Sum.inr (Sum.inl table))) := by simp [standaloneValidHeaderFMMSMStore]
    rw [written] at hit
    exact ⟨table, (Option.some.inj hit).symm, tableValid⟩
  · have different : ("sm3",m) ≠ ("sm3",n) := fun equal => same (Prod.mk.inj equal).2
    rw [sm3StoreOtherLookup n table cache ("sm3",m) different] at hit
    exact valid.2 m payload hit

public theorem sm3M3ChildModels {Other : Type} (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSharedM3Query n cache).2 := by
  refine ⟨standalone_valid_header_fmm_shared_m3_joint_models n cache valid.1, ?_⟩
  intro m payload hit
  have same : (standaloneValidHeaderFMMSharedM3Query n cache).2.lookup ("sm3",m) = cache.lookup ("sm3",m) := by
    have before := standalone_valid_header_fmm_marked_foreign_lookup cache "sm3" m
    have after := standalone_valid_header_fmm_marked_foreign_lookup (standaloneValidHeaderFMMSharedM3Query n cache).2 "sm3" m
    simp only [show ¬ ("sm3" = "d" ∨ "sm3" = "m3") by decide, ite_false] at before after
    rw [standalone_valid_header_fmm_shared_m3_foreign_preserved] at after
    exact after.symm.trans before
  rw [same] at hit
  exact valid.2 m payload hit

public theorem sm3FreshTableModels {Other : Type} (n : Nat) (positive : 0 < n)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMTableModels n (standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache).1 := by
  refine ⟨standalone_valid_header_fmm_sm3_produce_unique _ _ [] List.nodup_nil, ?_, ?_⟩
  · intro observe
    by_cases one : n = 1
    · rw [one, standalone_valid_header_fmm_sm3_one_actual_empty cache valid.1]
      unfold standaloneValidHeaderFMMSingleSourceMarkedCountObservation
      simp only [weightedTableObservation, List.map_nil, List.sum_nil, markedSingleSourceTable,
        Int.zero_mul, List.map_cons, List.sum_cons, Int.zero_add, int_prefix_sum_constant_zero]
    · exact (standalone_valid_header_fmm_sm3_actual_m3_WHOLE_count_models n (by omega) cache valid.1 observe).1
  · intro d l e o hit only
    by_cases one : n = 1
    · rw [one, standalone_valid_header_fmm_sm3_one_actual_empty cache valid.1]
      rfl
    · exact standalone_valid_header_fmm_sm3_actual_m3_default_zero_dictionary n (by omega) cache valid.1 d l e o hit only

def standaloneValidHeaderFMMSMQuery {Other : Type} (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) :
    StandaloneValidHeaderFMMSingleSourceMarkedTable × StandaloneValidHeaderFMMSMSharedCache Other :=
  match cache.lookup ("sm3",n) with
  | some (Sum.inr (Sum.inr (Sum.inl table))) => (table,cache)
  | _ =>
    let fresh := standaloneValidHeaderFMMSingleSourceMarkedFromM3 n cache
    (fresh.1,standaloneValidHeaderFMMSMStore n fresh.1 fresh.2)

theorem standalone_valid_header_fmm_sm3_memo_query_models {Other : Type} (n : Nat) (positive : 0 < n)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    StandaloneValidHeaderFMMSMTableModels n (standaloneValidHeaderFMMSMQuery n cache).1 ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMSMQuery n cache).2 := by
  cases lookup : cache.lookup ("sm3",n) with
  | none =>
    simp only [standaloneValidHeaderFMMSMQuery, lookup]
    have table := sm3FreshTableModels n positive cache valid
    have lower := sm3M3ChildModels (n - 1) cache valid
    exact ⟨table, sm3StoreModels n _ table _ lower⟩
  | some payload =>
    obtain ⟨table, same, model⟩ := valid.2 n payload lookup
    cases same
    simp only [standaloneValidHeaderFMMSMQuery, lookup]
    exact ⟨model,valid⟩

theorem standalone_valid_header_fmm_sm3_memo_hit_before_body {Other : Type} (n : Nat)
    (table : StandaloneValidHeaderFMMSingleSourceMarkedTable) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (hit : cache.lookup ("sm3",n) = some (Sum.inr (Sum.inr (Sum.inl table)))) :
    standaloneValidHeaderFMMSMQuery n cache = (table,cache) := by
  simp only [standaloneValidHeaderFMMSMQuery, hit]

theorem standalone_valid_header_fmm_sm3_memo_cold_models {Other : Type} :
    StandaloneValidHeaderFMMSMCacheModels (Other := Other) [] := by
  refine ⟨⟨standalone_valid_header_fmm_shared_cold_cache_models, standalone_valid_header_fmm_shared_m3_empty_models⟩, ?_⟩
  intro n payload hit
  cases hit

theorem standalone_valid_header_fmm_sm3_memo_ALL_default_zero_literal_getters {Other : Type}
    (n : Nat) (positive : 0 < n) (cache : StandaloneValidHeaderFMMSMSharedCache Other)
    (valid : StandaloneValidHeaderFMMSMCacheModels cache) (d l e o : Nat) (hit only : Bool) :
    standaloneCfgDictionaryRead (standaloneValidHeaderFMMSMQuery n cache).1 (d,l,e,hit,o,only) =
      (MarkedSingleSourceNumber n d l e hit o only : Int) :=
  (standalone_valid_header_fmm_sm3_memo_query_models n positive cache valid).1.2.2 d l e o hit only

theorem standalone_valid_header_fmm_sm3_memo_written_cell {Other : Type}
    (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache) :
    (standaloneValidHeaderFMMSMQuery n cache).2.lookup ("sm3",n) =
      some (Sum.inr (Sum.inr (Sum.inl (standaloneValidHeaderFMMSMQuery n cache).1))) := by
  cases lookup : cache.lookup ("sm3",n) with
  | none => simp [standaloneValidHeaderFMMSMQuery, lookup, standaloneValidHeaderFMMSMStore]
  | some payload =>
    obtain ⟨table,same,_⟩ := valid.2 n payload lookup
    cases same
    simp only [standaloneValidHeaderFMMSMQuery, lookup]

public theorem sm3M3ForeignLookup {Other : Type} (n : Nat)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notM : key.1 ≠ "m3") :
    (standaloneValidHeaderFMMSharedM3Query n cache).2.lookup key = cache.lookup key := by
  rcases key with ⟨tag,m⟩
  have before := standalone_valid_header_fmm_marked_foreign_lookup cache tag m
  have after := standalone_valid_header_fmm_marked_foreign_lookup (standaloneValidHeaderFMMSharedM3Query n cache).2 tag m
  have away : ¬ (tag = "d" ∨ tag = "m3") := fun hit => hit.elim notD notM
  simp only [away, ite_false] at before after
  rw [standalone_valid_header_fmm_shared_m3_foreign_preserved] at after
  exact after.symm.trans before

theorem standalone_valid_header_fmm_sm3_memo_foreign_lookup {Other : Type}
    (n : Nat) (cache : StandaloneValidHeaderFMMSMSharedCache Other) (key : String × Nat)
    (notD : key.1 ≠ "d") (notM : key.1 ≠ "m3") (notSM : key.1 ≠ "sm3") :
    (standaloneValidHeaderFMMSMQuery n cache).2.lookup key = cache.lookup key := by
  have different : key ≠ ("sm3",n) := fun same => notSM (congrArg Prod.fst same)
  unfold standaloneValidHeaderFMMSMQuery
  split <;> try rfl
  all_goals exact (sm3StoreOtherLookup n _ _ key different).trans (sm3M3ForeignLookup (n - 1) cache key notD notM)

end ReducibleFlow.Formal


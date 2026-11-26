module
public import StandaloneValidHeaderStrongFrontendBodies

@[expose] public section

/-! Actual public strong-header own cache with literal (n,"some") keys.
This certifies the SOME slice; other modes stay in the same key type and
are preserved without assuming their unproved count/grammar semantics. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderStrongMemo := List ((Nat × String) × Int)
abbrev StandaloneValidHeaderStrongSomeCaches := StandaloneValidHeaderStrongMemo × StandaloneValidHeaderSharedCaches

def StandaloneValidHeaderStrongSomeSliceModels (memo : StandaloneValidHeaderStrongMemo) : Prop :=
  (memo.map Prod.fst).Nodup ∧ ∀ entry ∈ memo, entry.fst.snd = "some" →
    entry.snd = standaloneValidHeaderStrongSomePublicValue entry.fst.fst

def StandaloneValidHeaderStrongSomeCachesModels (caches : StandaloneValidHeaderStrongSomeCaches) : Prop :=
  StandaloneValidHeaderStrongSomeSliceModels caches.fst ∧ StandaloneValidHeaderSharedModels caches.snd

def standaloneValidHeaderStrongMemoStore (key : Nat × String) (value : Int) (memo : StandaloneValidHeaderStrongMemo) :
    StandaloneValidHeaderStrongMemo := (key, value) :: memo.filter (fun entry => entry.fst != key)

theorem standalone_valid_header_strong_some_caches_empty_models :
    StandaloneValidHeaderStrongSomeCachesModels ([], [], [], [], [], [], [], []) :=
  ⟨⟨List.nodup_nil, fun _ member => by cases member⟩, standalone_valid_header_shared_empty_models⟩

theorem standalone_valid_header_strong_some_memo_lookup (memo : StandaloneValidHeaderStrongMemo)
    (models : StandaloneValidHeaderStrongSomeSliceModels memo) (n : Nat) (value : Int)
    (found : memo.lookup (n, "some") = some value) : value = standaloneValidHeaderStrongSomePublicValue n := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 ((n, "some"), value) (by rw [same]; simp) rfl

theorem standalone_valid_header_strong_some_memo_store_models (memo : StandaloneValidHeaderStrongMemo)
    (models : StandaloneValidHeaderStrongSomeSliceModels memo) (n : Nat) (value : Int)
    (correct : value = standaloneValidHeaderStrongSomePublicValue n) :
    StandaloneValidHeaderStrongSomeSliceModels (standaloneValidHeaderStrongMemoStore (n, "some") value memo) := by
  constructor
  · apply List.nodup_cons.mpr
    constructor
    · intro member
      obtain ⟨entry, filtered, same⟩ := List.mem_map.mp member
      have different := (List.mem_filter.mp filtered).2
      simp only [same, bne_self_eq_false] at different
      cases different
    · exact List.Nodup.sublist (List.filter_sublist.map Prod.fst) models.1
  · intro entry member mode
    rcases List.mem_cons.mp member with equal | old
    · subst entry; exact correct
    · exact models.2 entry (List.mem_filter.mp old).1 mode

def standaloneValidHeaderStrongSomeCachedQuery (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches) :
    Option Int × StandaloneValidHeaderStrongSomeCaches :=
  match caches.fst.lookup (n, "some") with
  | some value => (some value, caches)
  | none =>
    let result := standaloneValidHeaderStrongSomeBody n caches.snd
    match result.fst with
    | none => (none, (caches.fst, result.snd))
    | some value => (some value, (standaloneValidHeaderStrongMemoStore (n, "some") value caches.fst, result.snd))

theorem standalone_valid_header_strong_some_cached_query_models (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongSomeCachedQuery n caches).fst = some (standaloneValidHeaderStrongSomePublicValue n) ∧
      StandaloneValidHeaderStrongSomeCachesModels (standaloneValidHeaderStrongSomeCachedQuery n caches).snd := by
  cases found : caches.fst.lookup (n, "some") with
  | some value =>
    simp only [standaloneValidHeaderStrongSomeCachedQuery, found]
    exact ⟨congrArg some (standalone_valid_header_strong_some_memo_lookup caches.fst models.1 n value found), models⟩
  | none =>
    have body := standalone_valid_header_strong_some_body_models n caches.snd models.2
    rw [standaloneValidHeaderStrongSomeCachedQuery, found]
    dsimp only
    rw [body.1]
    exact ⟨rfl, standalone_valid_header_strong_some_memo_store_models _ models.1 n _ rfl, body.2⟩

theorem standalone_valid_header_strong_some_cached_query_literal_positive (n : Nat) (positive : 0 < n)
    (caches : StandaloneValidHeaderStrongSomeCaches) (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    (standaloneValidHeaderStrongSomeCachedQuery n caches).fst = some (SomewhereStrongNumber n : Int) := by
  have result := (standalone_valid_header_strong_some_cached_query_models n caches models).1
  rw [standaloneValidHeaderStrongSomePublicValue, ite_eq_right (by omega)] at result
  exact result

theorem standalone_valid_header_strong_some_cached_query_hit (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (value : Int) (found : caches.fst.lookup (n, "some") = some value) :
    standaloneValidHeaderStrongSomeCachedQuery n caches = (some value, caches) := by
  rw [standaloneValidHeaderStrongSomeCachedQuery, found]

theorem standalone_valid_header_strong_some_cached_parent (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (value : Int) (success : (standaloneValidHeaderStrongSomeCachedQuery n caches).fst = some value) :
    (standaloneValidHeaderStrongSomeCachedQuery n caches).snd.fst.lookup (n, "some") = some value := by
  cases found : caches.fst.lookup (n, "some") with
  | some stored => simp only [standaloneValidHeaderStrongSomeCachedQuery, found] at success ⊢; exact success
  | none =>
    simp only [standaloneValidHeaderStrongSomeCachedQuery, found] at success ⊢
    cases body : (standaloneValidHeaderStrongSomeBody n caches.snd).fst with
    | none => simp only [body] at success; cases success
    | some stored =>
      simp only [body] at success ⊢
      exact List.lookup_cons_self.trans success

theorem standalone_valid_header_strong_some_cached_repeat (n : Nat) (caches : StandaloneValidHeaderStrongSomeCaches)
    (models : StandaloneValidHeaderStrongSomeCachesModels caches) :
    standaloneValidHeaderStrongSomeCachedQuery n (standaloneValidHeaderStrongSomeCachedQuery n caches).snd =
      standaloneValidHeaderStrongSomeCachedQuery n caches := by
  have value := (standalone_valid_header_strong_some_cached_query_models n caches models).1
  have parent := standalone_valid_header_strong_some_cached_parent n caches _ value
  rw [standalone_valid_header_strong_some_cached_query_hit n _ _ parent]
  exact Prod.ext value.symm rfl

end ReducibleFlow.Formal


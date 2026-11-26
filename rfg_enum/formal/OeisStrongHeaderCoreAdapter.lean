module
public import OeisStrongHeaderExports
public import StandaloneEverywhereVall

@[expose] public section

/-! Actual core count_labeled_strong_s_valid(n,2) dispatch: invalid
(n,2) payload, THEN s==n Vall, THEN the protected TWO backend. The
standalone callback instead rejects with n. Both positive counts agree
without a computed size-two control or an assumed Vall callback. -/
namespace ReducibleFlow.Formal

abbrev OeisStrongTwoCoreState := StandaloneEverywhereFlatState × StandaloneValidHeaderStrongSomeCaches

def OeisStrongTwoCoreModels (state : OeisStrongTwoCoreState) : Prop :=
  StandaloneEverywhereFlatModels state.fst ∧ StandaloneValidHeaderStrongSomeCachesModels state.snd

def oeisStrongTwoErrorAdapter : Except (Nat × Nat) (Option Int) → Except Nat (Option Int)
  | .error pair => .error pair.fst
  | .ok value => .ok value

def oeisStrongTwoCoreQuery (n : Nat) (state : OeisStrongTwoCoreState) :
    Except (Nat × Nat) (Option Int) × OeisStrongTwoCoreState :=
  if ¬ (1 ≤ 2 ∧ 2 ≤ n) then (.error (n, 2), state) else
  if 2 = n then
    let vall := standaloneEverywhereVallQuery (n : Int) state.fst
    (.ok (some (vall.fst : Int)), (vall.snd, state.snd))
  else
    let two := standaloneValidHeaderStrongTwoFrontend n state.snd
    (two.fst.mapError (fun failed => (failed, 2)), (state.fst, two.snd))

theorem oeis_strong_two_core_error (n : Nat) (small : n < 2) (state : OeisStrongTwoCoreState) :
    oeisStrongTwoCoreQuery n state = (.error (n, 2), state) := by
  rw [oeisStrongTwoCoreQuery, ite_eq_left (by omega)]

theorem oeis_strong_two_core_size_two_dispatch (state : OeisStrongTwoCoreState) :
    oeisStrongTwoCoreQuery 2 state =
      (.ok (some ((standaloneEverywhereVallQuery 2 state.fst).fst : Int)),
        ((standaloneEverywhereVallQuery 2 state.fst).snd, state.snd)) := by
  rw [oeisStrongTwoCoreQuery, ite_eq_right (by omega), ite_eq_left rfl]
  rfl

theorem oeis_strong_two_core_vall_literal : A400123Native 2 = OeisStrongTwoHeadersNumber 2 := by
  rw [a400123_native_export, a400123_literal_count, oeis_strong_two_literal_count, root_moment_all]

theorem oeis_strong_two_core_query_models (n : Nat) (state : OeisStrongTwoCoreState)
    (models : OeisStrongTwoCoreModels state) :
    (oeisStrongTwoCoreQuery n state).fst =
        (if n < 2 then .error (n, 2) else .ok (some (OeisStrongTwoHeadersNumber n : Int))) ∧
      OeisStrongTwoCoreModels (oeisStrongTwoCoreQuery n state).snd := by
  by_cases small : n < 2
  · rw [oeis_strong_two_core_error n small state, ite_eq_left small]
    exact ⟨rfl, models⟩
  · rw [ite_eq_right small]
    by_cases two : 2 = n
    · subst n
      have vall := standalone_everywhere_vall_query_models 2 state.fst models.1
      rw [oeis_strong_two_core_size_two_dispatch, vall.1, show (2 : Int).toNat = 2 from rfl,
        oeis_strong_two_core_vall_literal]
      exact ⟨rfl, vall.2, models.2⟩
    · have queried := standalone_valid_header_strong_two_frontend_models n state.snd models.2
      rw [ite_eq_right small, ← oeis_strong_two_literal_count] at queried
      rw [oeisStrongTwoCoreQuery, ite_eq_right (by omega), ite_eq_right two]
      dsimp only
      exact ⟨by rw [queried.1]; rfl, models.1, queried.2⟩

theorem oeis_strong_two_core_public_callback_equivalence (n : Nat) (state : OeisStrongTwoCoreState)
    (models : OeisStrongTwoCoreModels state) :
    oeisStrongTwoErrorAdapter (oeisStrongTwoCoreQuery n state).fst =
      (standaloneValidHeaderStrongTwoFrontend n state.snd).fst := by
  rw [(oeis_strong_two_core_query_models n state models).1,
    (standalone_valid_header_strong_two_frontend_models n state.snd models.2).1,
    ← oeis_strong_two_literal_count]
  by_cases small : n < 2
  · rw [ite_eq_left small, ite_eq_left small]; rfl
  · rw [ite_eq_right small, ite_eq_right small]; rfl

def OeisStrongTwoCoreNative (n : Nat) : Except (Nat × Nat) (Option Int) :=
  (oeisStrongTwoCoreQuery n (([], [], none), ([], [], [], [], [], [], [], []))).fst

theorem oeis_strong_two_core_native_export (n : Nat) (size : 2 ≤ n) :
    OeisStrongTwoCoreNative n = .ok (some (OeisStrongTwoHeadersNumber n : Int)) := by
  rw [OeisStrongTwoCoreNative,
    (oeis_strong_two_core_query_models n _ ⟨standalone_everywhere_flat_empty_models,
      standalone_valid_header_strong_some_caches_empty_models⟩).1, ite_eq_right (by omega)]

end ReducibleFlow.Formal


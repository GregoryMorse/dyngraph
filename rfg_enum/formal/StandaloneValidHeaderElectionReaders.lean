module
public import StandaloneValidHeaderElectionD2History

@[expose] public section

/-! Bounded array readers agree with mathematical kernels only at consumed
positive indices. This proves equality of the complete actual B2/D2 runs,
including BOTH returned caches, without altering source sentinels. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_election_b2_row_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (m : Nat)
    (ordinarySame : actualOrdinary m = ordinary m) (correctionSame : actualCorrection m = correction m)
    (left right : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionB2Memo → Int × StandaloneValidHeaderElectionB2Memo)
    (same : ∀ next, next.fst = key.fst - m → ∀ memo, left next memo = right next memo)
    (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Row actualOrdinary actualCorrection left key m memo =
      standaloneValidHeaderElectionB2Row ordinary correction right key m memo := by
  unfold standaloneValidHeaderElectionB2Row
  rw [ordinarySame, correctionSame]
  simp only [same (key.fst - m, key.snd.fst - 1, key.snd.snd) rfl,
    same (key.fst - m, key.snd.fst, key.snd.snd - 1) rfl]

theorem standalone_valid_header_election_b2_fuel_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (bound : Nat) (readers : ∀ m, 0 < m → m ≤ bound → actualOrdinary m = ordinary m ∧ actualCorrection m = correction m)
    (fuel : Nat) (key : StandaloneValidHeaderElectionB2Key) (within : key.fst ≤ bound)
    (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Fuel actualOrdinary actualCorrection fuel key memo =
      standaloneValidHeaderElectionB2Fuel ordinary correction fuel key memo := by
  induction fuel generalizing key memo with
  | zero => rfl
  | succ fuel ih =>
    cases found : memo.lookup key with
    | some value => simp only [standaloneValidHeaderElectionB2Fuel, found]
    | none =>
      simp only [standaloneValidHeaderElectionB2Fuel, found]
      by_cases empty : key.snd.fst + key.snd.snd = 0
      · rw [ite_eq_left empty, ite_eq_left empty]
      · rw [ite_eq_right empty, ite_eq_right empty]
        by_cases zero : key.fst = 0
        · rw [ite_eq_left zero, ite_eq_left zero]
        · rw [ite_eq_right zero, ite_eq_right zero]
          have same := standalone_valid_header_scalar_terms_congr
            (standaloneValidHeaderElectionB2Row actualOrdinary actualCorrection (standaloneValidHeaderElectionB2Fuel actualOrdinary actualCorrection fuel) key)
            (standaloneValidHeaderElectionB2Row ordinary correction (standaloneValidHeaderElectionB2Fuel ordinary correction fuel) key)
            (fun _ value => value) (List.range' 1 key.fst) (fun m member state => by
              have limits := List.mem_range'.mp member
              have coefficients := readers m (by omega) (by omega)
              exact standalone_valid_header_election_b2_row_readers ordinary correction actualOrdinary actualCorrection key m coefficients.1 coefficients.2 _ _
                (fun next shape current => ih next (by omega) current) state) memo
          rw [same]

theorem standalone_valid_header_election_b2_query_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (bound : Nat) (readers : ∀ m, 0 < m → m ≤ bound → actualOrdinary m = ordinary m ∧ actualCorrection m = correction m)
    (key : StandaloneValidHeaderElectionB2Key) (within : key.fst ≤ bound) (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Query actualOrdinary actualCorrection key memo =
      standaloneValidHeaderElectionB2Query ordinary correction key memo :=
  standalone_valid_header_election_b2_fuel_readers ordinary correction actualOrdinary actualCorrection bound readers _ key within memo

theorem standalone_valid_header_election_d2_row_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (bound : Nat) (readers : ∀ m, 0 < m → m ≤ bound → actualOrdinary m = ordinary m ∧ actualCorrection m = correction m)
    (key selected : StandaloneValidHeaderElectionB2Key) (within : selected.fst ≤ bound)
    (left right : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches)
    (same : ∀ state, left (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd) state =
      right (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd) state)
    (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Row actualOrdinary actualCorrection left key selected caches =
      standaloneValidHeaderElectionD2Row ordinary correction right key selected caches := by
  unfold standaloneValidHeaderElectionD2Row
  rw [standalone_valid_header_election_b2_query_readers ordinary correction actualOrdinary actualCorrection bound readers selected within]
  simp only [same]

theorem standalone_valid_header_election_d2_fuel_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (bound : Nat) (readers : ∀ m, 0 < m → m ≤ bound → actualOrdinary m = ordinary m ∧ actualCorrection m = correction m)
    (fuel : Nat) (key : StandaloneValidHeaderElectionB2Key) (within : key.fst ≤ bound)
    (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Fuel actualOrdinary actualCorrection fuel key caches =
      standaloneValidHeaderElectionD2Fuel ordinary correction fuel key caches := by
  induction fuel generalizing key caches with
  | zero => rfl
  | succ fuel ih =>
    cases found : caches.fst.lookup key with
    | some value => simp only [standaloneValidHeaderElectionD2Fuel, found]
    | none =>
      simp only [standaloneValidHeaderElectionD2Fuel, found]
      have same := standalone_valid_header_election_d2_terms_congr
        (standaloneValidHeaderElectionD2Row actualOrdinary actualCorrection (standaloneValidHeaderElectionD2Fuel actualOrdinary actualCorrection fuel) key)
        (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction fuel) key)
        (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) (fun selected member state => by
          have limits := standalone_valid_header_election_d2_actual_indices key selected member
          exact standalone_valid_header_election_d2_row_readers ordinary correction actualOrdinary actualCorrection bound readers key selected (by omega) _ _
            (fun current => ih (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd) (by dsimp only; omega) current) state) caches
      rw [same]

theorem standalone_valid_header_election_d2_query_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (bound : Nat) (readers : ∀ m, 0 < m → m ≤ bound → actualOrdinary m = ordinary m ∧ actualCorrection m = correction m)
    (key : StandaloneValidHeaderElectionB2Key) (within : key.fst ≤ bound) (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Query actualOrdinary actualCorrection key caches =
      standaloneValidHeaderElectionD2Query ordinary correction key caches :=
  standalone_valid_header_election_d2_fuel_readers ordinary correction actualOrdinary actualCorrection bound readers _ key within caches

theorem standalone_valid_header_election_d2_requests_readers (ordinary correction actualOrdinary actualCorrection : Nat → Int)
    (bound : Nat) (readers : ∀ m, 0 < m → m ≤ bound → actualOrdinary m = ordinary m ∧ actualCorrection m = correction m)
    (keys : List StandaloneValidHeaderElectionB2Key) (within : ∀ key ∈ keys, key.fst ≤ bound)
    (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Requests actualOrdinary actualCorrection keys caches =
      standaloneValidHeaderElectionD2Requests ordinary correction keys caches := by
  induction keys generalizing caches with
  | nil => rfl
  | cons key keys ih =>
    simp only [standaloneValidHeaderElectionD2Requests,
      standalone_valid_header_election_d2_query_readers ordinary correction actualOrdinary actualCorrection bound readers key (within key List.mem_cons_self)]
    rw [ih (fun next member => within next (List.mem_cons_of_mem key member))]

end ReducibleFlow.Formal


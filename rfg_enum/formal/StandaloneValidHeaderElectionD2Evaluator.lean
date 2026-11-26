module
public import StandaloneValidHeaderElectionD2MemoState

@[expose] public section

/-! Actual D2 numerical cache evaluator, with literal nested-loop indices,
same live B2 cache and both zero skips. Full-profile count models include
the literal initial empty-unit seed; recursive contracts are derived. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionD2Fuel (ordinary correction : Nat → Int) : Nat →
    StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches
  | 0, _, caches => (0, caches)
  | fuel + 1, key, caches =>
    match caches.fst.lookup key with
    | some value => (value, caches)
    | none =>
      let terms := standaloneValidHeaderElectionD2Terms
        (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction fuel) key)
        (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) caches
      (terms.fst, (standaloneValidHeaderScalarStore key terms.fst terms.snd.fst, terms.snd.snd))

theorem standalone_valid_header_election_d2_fuel_models (ordinary correction : Nat → Int) (fuel : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (enough : key.fst < fuel)
    (caches : StandaloneValidHeaderElectionD2Caches) (models : StandaloneValidHeaderElectionD2Models ordinary correction caches) :
    (standaloneValidHeaderElectionD2Fuel ordinary correction fuel key caches).fst = standaloneValidHeaderElectionD2Value ordinary correction key ∧
      StandaloneValidHeaderElectionD2Models ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction fuel key caches).snd := by
  induction fuel generalizing key caches with
  | zero => omega
  | succ fuel ih =>
    cases found : caches.fst.lookup key with
    | some value =>
      rw [standaloneValidHeaderElectionD2Fuel, found]
      exact ⟨standalone_valid_header_scalar_lookup _ caches.fst models.1.1 key value found, models⟩
    | none =>
      rw [standaloneValidHeaderElectionD2Fuel, found]
      by_cases empty : key.fst = 0
      · rw [standalone_valid_header_election_d2_zero_vertex_indices key empty]
        dsimp only [standaloneValidHeaderElectionD2Terms]
        have correct := standalone_valid_header_election_d2_zero_vertex_miss_count ordinary correction key empty caches models found
        exact ⟨correct, standalone_valid_header_election_d2_store_models ordinary correction caches models key 0 correct⟩
      · have terms := standalone_valid_header_election_d2_terms_models
          (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction fuel) key)
          (fun _ value => value)
          (fun selected => signedColoredSourceRecurrenceTerm ordinary correction key.fst selected.fst key.snd.fst key.snd.snd selected.snd.fst selected.snd.snd)
          (StandaloneValidHeaderElectionD2Models ordinary correction) (standaloneValidHeaderElectionD2Indices key)
          (fun selected member state valid => by
            have bounds := standalone_valid_header_election_d2_actual_indices key selected member
            exact standalone_valid_header_election_d2_row_models ordinary correction _ key selected bounds.2.2.2.2.2 bounds.2.2.1
              (fun next proper current currentModels => ih next (by omega) current currentModels) state valid) caches models
        have correct : (standaloneValidHeaderElectionD2Terms
            (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction fuel) key)
            (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) caches).fst = standaloneValidHeaderElectionD2Value ordinary correction key := by
          rw [terms.1]
          exact standalone_valid_header_election_d2_index_sum ordinary correction key (by omega)
        exact ⟨correct, standalone_valid_header_election_d2_store_models ordinary correction _ terms.2 key _ correct⟩

theorem standalone_valid_header_election_d2_fuel_stable (ordinary correction : Nat → Int) (left right : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (enoughLeft : key.fst < left) (enoughRight : key.fst < right)
    (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Fuel ordinary correction left key caches =
      standaloneValidHeaderElectionD2Fuel ordinary correction right key caches := by
  induction left generalizing right key caches with
  | zero => omega
  | succ left ih =>
    cases right with
    | zero => omega
    | succ right =>
      cases found : caches.fst.lookup key with
      | some value => simp only [standaloneValidHeaderElectionD2Fuel, found]
      | none =>
        simp only [standaloneValidHeaderElectionD2Fuel, found]
        have same := standalone_valid_header_election_d2_terms_congr
          (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction left) key)
          (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction right) key)
          (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) (fun selected member state => by
            have bounds := standalone_valid_header_election_d2_actual_indices key selected member
            exact standalone_valid_header_election_d2_row_congr ordinary correction _ _ key selected
              (fun current => ih right (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd)
                (by dsimp only; omega) (by dsimp only; omega) current) state) caches
        rw [same]

def standaloneValidHeaderElectionD2Query (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) : Int × StandaloneValidHeaderElectionD2Caches :=
  standaloneValidHeaderElectionD2Fuel ordinary correction (key.fst + 1) key caches

theorem standalone_valid_header_election_d2_source_equation (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Query ordinary correction key caches =
      match caches.fst.lookup key with
      | some value => (value, caches)
      | none =>
        let terms := standaloneValidHeaderElectionD2Terms
          (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Query ordinary correction) key)
          (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) caches
        (terms.fst, (standaloneValidHeaderScalarStore key terms.fst terms.snd.fst, terms.snd.snd)) := by
  rw [standaloneValidHeaderElectionD2Query, standaloneValidHeaderElectionD2Fuel]
  cases found : caches.fst.lookup key with
  | some value => rfl
  | none =>
    dsimp only
    have same := standalone_valid_header_election_d2_terms_congr
      (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction key.fst) key)
      (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Query ordinary correction) key)
      (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) (fun selected member state => by
        have bounds := standalone_valid_header_election_d2_actual_indices key selected member
        exact standalone_valid_header_election_d2_row_congr ordinary correction _ _ key selected
          (fun current => standalone_valid_header_election_d2_fuel_stable ordinary correction key.fst
            ((key.fst - selected.fst) + 1) (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd)
            bounds.2.2.2.2.2 (Nat.lt_succ_self _) current) state) caches
    rw [same]

theorem standalone_valid_header_election_d2_query_models (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches)
    (models : StandaloneValidHeaderElectionD2Models ordinary correction caches) :
    (standaloneValidHeaderElectionD2Query ordinary correction key caches).fst = standaloneValidHeaderElectionD2Value ordinary correction key ∧
      StandaloneValidHeaderElectionD2Models ordinary correction (standaloneValidHeaderElectionD2Query ordinary correction key caches).snd :=
  standalone_valid_header_election_d2_fuel_models ordinary correction _ key (Nat.lt_succ_self _) caches models

theorem standalone_valid_header_election_d2_query_native (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches)
    (models : StandaloneValidHeaderElectionD2Models ordinary correction caches) :
    (standaloneValidHeaderElectionD2Query ordinary correction key caches).fst =
      signedColoredAcyclicInventoryTable ordinary correction key.fst key.snd.fst key.snd.snd :=
  (standalone_valid_header_election_d2_query_models ordinary correction key caches models).1.trans
    (signed_colored_acyclic_inventory_table_exact ordinary correction key.fst key.snd.fst key.snd.snd).symm

end ReducibleFlow.Formal


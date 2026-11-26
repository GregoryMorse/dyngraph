module
public import StandaloneValidHeaderElectionD2Evaluator

@[expose] public section

/-! Both unbounded cache key sets survive every actual D2 request;
hits and repeats preserve the complete returned state. -/
namespace ReducibleFlow.Formal

def StandaloneValidHeaderElectionD2Retains (before after : StandaloneValidHeaderElectionD2Caches) : Prop :=
  StandaloneValidHeaderScalarRetains before.fst after.fst ∧ StandaloneValidHeaderScalarRetains before.snd after.snd

theorem standalone_valid_header_election_d2_retains_refl (caches : StandaloneValidHeaderElectionD2Caches) :
    StandaloneValidHeaderElectionD2Retains caches caches :=
  ⟨standalone_valid_header_scalar_retains_refl _, standalone_valid_header_scalar_retains_refl _⟩

theorem standalone_valid_header_election_d2_retains_trans (before middle after : StandaloneValidHeaderElectionD2Caches)
    (first : StandaloneValidHeaderElectionD2Retains before middle) (later : StandaloneValidHeaderElectionD2Retains middle after) :
    StandaloneValidHeaderElectionD2Retains before after :=
  ⟨standalone_valid_header_scalar_retains_trans _ _ _ first.1 later.1,
    standalone_valid_header_scalar_retains_trans _ _ _ first.2 later.2⟩

theorem standalone_valid_header_election_d2_row_retains (ordinary correction : Nat → Int)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches)
    (key selected : StandaloneValidHeaderElectionB2Key)
    (callback : ∀ next state, StandaloneValidHeaderElectionD2Retains state (child next state).snd)
    (caches : StandaloneValidHeaderElectionD2Caches) :
    StandaloneValidHeaderElectionD2Retains caches (standaloneValidHeaderElectionD2Row ordinary correction child key selected caches).snd := by
  have block : StandaloneValidHeaderElectionD2Retains caches
      (caches.fst, (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).snd) :=
    ⟨standalone_valid_header_scalar_retains_refl _, standalone_valid_header_election_b2_query_retains ordinary correction selected caches.snd⟩
  rw [standaloneValidHeaderElectionD2Row]
  dsimp only
  by_cases zeroB : (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).fst = 0
  · rw [ite_eq_left zeroB]; exact block
  · rw [ite_eq_right zeroB]
    have rest := standalone_valid_header_election_d2_retains_trans caches _ _ block
      (callback (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd) _)
    split <;> exact rest

theorem standalone_valid_header_election_d2_fuel_retains (ordinary correction : Nat → Int) (fuel : Nat)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    StandaloneValidHeaderElectionD2Retains caches (standaloneValidHeaderElectionD2Fuel ordinary correction fuel key caches).snd := by
  induction fuel generalizing key caches with
  | zero => exact standalone_valid_header_election_d2_retains_refl caches
  | succ fuel ih =>
    cases found : caches.fst.lookup key with
    | some value => rw [standaloneValidHeaderElectionD2Fuel, found]; exact standalone_valid_header_election_d2_retains_refl caches
    | none =>
      rw [standaloneValidHeaderElectionD2Fuel, found]
      have terms := standalone_valid_header_election_d2_terms_preserves
        (standaloneValidHeaderElectionD2Row ordinary correction (standaloneValidHeaderElectionD2Fuel ordinary correction fuel) key)
        (fun _ value => value) (standaloneValidHeaderElectionD2Indices key) StandaloneValidHeaderElectionD2Retains
        standalone_valid_header_election_d2_retains_refl standalone_valid_header_election_d2_retains_trans
        (fun selected _ state => standalone_valid_header_election_d2_row_retains ordinary correction _ key selected ih state) caches
      exact ⟨fun target member => standalone_valid_header_scalar_store_keeps_key _ key target _ (terms.1 target member), terms.2⟩

theorem standalone_valid_header_election_d2_query_retains (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    StandaloneValidHeaderElectionD2Retains caches (standaloneValidHeaderElectionD2Query ordinary correction key caches).snd :=
  standalone_valid_header_election_d2_fuel_retains ordinary correction _ key caches

theorem standalone_valid_header_election_d2_query_hit (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches)
    (value : Int) (found : caches.fst.lookup key = some value) :
    standaloneValidHeaderElectionD2Query ordinary correction key caches = (value, caches) := by
  rw [standalone_valid_header_election_d2_source_equation, found]

theorem standalone_valid_header_election_d2_query_parent (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    (standaloneValidHeaderElectionD2Query ordinary correction key caches).snd.fst.lookup key =
      some (standaloneValidHeaderElectionD2Query ordinary correction key caches).fst := by
  rw [standalone_valid_header_election_d2_source_equation]
  cases found : caches.fst.lookup key with
  | some value => exact found
  | none => exact standalone_valid_header_scalar_store_getter _ _ _

theorem standalone_valid_header_election_d2_query_repeat (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Query ordinary correction key (standaloneValidHeaderElectionD2Query ordinary correction key caches).snd =
      standaloneValidHeaderElectionD2Query ordinary correction key caches := by
  rw [standalone_valid_header_election_d2_query_hit ordinary correction key _ _
    (standalone_valid_header_election_d2_query_parent ordinary correction key caches)]

theorem standalone_valid_header_election_d2_seed_hit (ordinary correction : Nat → Int) :
    standaloneValidHeaderElectionD2Query ordinary correction (0, 0, 0) standaloneValidHeaderElectionD2Initial =
      (1, standaloneValidHeaderElectionD2Initial) := by
  apply standalone_valid_header_election_d2_query_hit
  rfl

end ReducibleFlow.Formal


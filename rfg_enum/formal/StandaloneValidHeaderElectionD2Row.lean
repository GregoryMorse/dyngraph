module
public import StandaloneValidHeaderElectionD2Counts

@[expose] public section

/-! ACTUAL D2 row fetches cached B2 first; zero b skips child retaining
B2 effects, zero child retains BOTH states. Seed0001 belongs to D2's
model, because an unseeded empty cache is not the literal source program. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderElectionD2Memo := StandaloneValidHeaderScalarMemo StandaloneValidHeaderElectionB2Key
abbrev StandaloneValidHeaderElectionD2Caches := StandaloneValidHeaderElectionD2Memo × StandaloneValidHeaderElectionB2Memo

noncomputable def standaloneValidHeaderElectionD2Value (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) : Int :=
  SignedColoredAcyclicInventoryNumber ordinary correction key.fst key.snd.fst key.snd.snd

def StandaloneValidHeaderElectionD2Models (ordinary correction : Nat → Int)
    (caches : StandaloneValidHeaderElectionD2Caches) : Prop :=
  (StandaloneValidHeaderScalarModels (standaloneValidHeaderElectionD2Value ordinary correction) caches.fst ∧
    caches.fst.lookup (0, 0, 0) = some 1) ∧ StandaloneValidHeaderElectionB2Models ordinary correction caches.snd

def standaloneValidHeaderElectionD2Row (ordinary correction : Nat → Int)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches)
    (key selected : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches) :
    Int × StandaloneValidHeaderElectionD2Caches :=
  let block := standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd
  if block.fst = 0 then (0, (caches.fst, block.snd)) else
  let rest := child (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd)
    (caches.fst, block.snd)
  if rest.fst = 0 then (0, rest.snd) else
  ((if (selected.snd.fst + selected.snd.snd) % 2 = 1 then (1 : Int) else -1) *
    (Binomial key.fst selected.fst : Int) * block.fst *
      ((1 : Nat) <<< (selected.fst * (key.snd.fst - selected.snd.fst))) * rest.fst, rest.snd)

theorem standalone_valid_header_election_d2_row_models (ordinary correction : Nat → Int)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches)
    (key selected : StandaloneValidHeaderElectionB2Key)
    (proper : key.fst - selected.fst < key.fst) (nonempty : 0 < selected.snd.fst + selected.snd.snd)
    (callback : ∀ next, next.fst < key.fst → ∀ state, StandaloneValidHeaderElectionD2Models ordinary correction state →
      (child next state).fst = standaloneValidHeaderElectionD2Value ordinary correction next ∧
        StandaloneValidHeaderElectionD2Models ordinary correction (child next state).snd)
    (caches : StandaloneValidHeaderElectionD2Caches) (models : StandaloneValidHeaderElectionD2Models ordinary correction caches) :
    (standaloneValidHeaderElectionD2Row ordinary correction child key selected caches).fst =
        signedColoredSourceRecurrenceTerm ordinary correction key.fst selected.fst key.snd.fst key.snd.snd selected.snd.fst selected.snd.snd ∧
      StandaloneValidHeaderElectionD2Models ordinary correction (standaloneValidHeaderElectionD2Row ordinary correction child key selected caches).snd := by
  have block := standalone_valid_header_election_b2_query_models ordinary correction selected caches.snd models.2
  rw [standaloneValidHeaderElectionD2Row]
  dsimp only
  by_cases zeroB : (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).fst = 0
  · rw [ite_eq_left zeroB]
    have countZero : SignedColoredPartitionNumber ordinary correction selected.fst selected.snd.fst selected.snd.snd = 0 := block.1.symm.trans zeroB
    constructor
    · rw [signedColoredSourceRecurrenceTerm, countZero, Int.mul_zero, Int.zero_mul, Int.zero_mul]
    · exact ⟨models.1, block.2⟩
  · rw [ite_eq_right zeroB]
    have rest := callback (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd)
      proper (caches.fst, (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).snd) ⟨models.1, block.2⟩
    by_cases zeroR : (child (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd)
        (caches.fst, (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).snd)).fst = 0
    · rw [ite_eq_left zeroR]
      have countZero : SignedColoredAcyclicInventoryNumber ordinary correction (key.fst - selected.fst)
          (key.snd.fst - selected.snd.fst) (key.snd.snd - selected.snd.snd) = 0 := rest.1.symm.trans zeroR
      constructor
      · rw [signedColoredSourceRecurrenceTerm, countZero, Int.mul_zero]
      · exact rest.2
    · rw [ite_eq_right zeroR, block.1, rest.1,
        standalone_valid_header_election_d2_source_sign _ nonempty, Nat.one_shiftLeft]
      exact ⟨rfl, rest.2⟩

theorem standalone_valid_header_election_d2_zero_b_preserves_block_effects (ordinary correction : Nat → Int)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches)
    (key selected : StandaloneValidHeaderElectionB2Key) (caches : StandaloneValidHeaderElectionD2Caches)
    (zero : (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).fst = 0) :
    standaloneValidHeaderElectionD2Row ordinary correction child key selected caches =
      (0, (caches.fst, (standaloneValidHeaderElectionB2Query ordinary correction selected caches.snd).snd)) := by
  rw [standaloneValidHeaderElectionD2Row]
  dsimp only
  rw [ite_eq_left zero]

theorem standalone_valid_header_election_d2_row_congr (ordinary correction : Nat → Int)
    (left right : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionD2Caches → Int × StandaloneValidHeaderElectionD2Caches)
    (key selected : StandaloneValidHeaderElectionB2Key)
    (same : ∀ state, left (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd) state =
      right (key.fst - selected.fst, key.snd.fst - selected.snd.fst, key.snd.snd - selected.snd.snd) state)
    (caches : StandaloneValidHeaderElectionD2Caches) :
    standaloneValidHeaderElectionD2Row ordinary correction left key selected caches =
      standaloneValidHeaderElectionD2Row ordinary correction right key selected caches := by
  unfold standaloneValidHeaderElectionD2Row
  simp only [same]

/-! The written triple-index loop threads BOTH caches in the source order. -/
def standaloneValidHeaderElectionD2Terms {State : Type} (query : StandaloneValidHeaderElectionB2Key → State → Int × State)
    (contribution : StandaloneValidHeaderElectionB2Key → Int → Int) : List StandaloneValidHeaderElectionB2Key → State → Int × State
  | [], state => (0, state)
  | k :: indices, state =>
    let first := query k state
    let term := contribution k first.fst
    let later := standaloneValidHeaderElectionD2Terms query contribution indices first.snd
    (term + later.fst, later.snd)

theorem standalone_valid_header_election_d2_terms_models {State : Type}
    (query : StandaloneValidHeaderElectionB2Key → State → Int × State) (contribution : StandaloneValidHeaderElectionB2Key → Int → Int)
    (value : StandaloneValidHeaderElectionB2Key → Int) (model : State → Prop) (indices : List StandaloneValidHeaderElectionB2Key)
    (callback : ∀ k ∈ indices, ∀ state, model state → (query k state).fst = value k ∧ model (query k state).snd)
    (state : State) (valid : model state) :
    (standaloneValidHeaderElectionD2Terms query contribution indices state).fst =
        (indices.map (fun k => contribution k (value k))).sum ∧
      model (standaloneValidHeaderElectionD2Terms query contribution indices state).snd := by
  induction indices generalizing state with
  | nil => exact ⟨rfl, valid⟩
  | cons k indices ih =>
    have first := callback k List.mem_cons_self state valid
    have later := ih (fun i member => callback i (List.mem_cons_of_mem k member)) _ first.2
    constructor
    · change contribution k (query k state).fst + (standaloneValidHeaderElectionD2Terms query contribution indices _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_election_d2_terms_congr {State : Type}
    (left right : StandaloneValidHeaderElectionB2Key → State → Int × State) (contribution : StandaloneValidHeaderElectionB2Key → Int → Int) (indices : List StandaloneValidHeaderElectionB2Key)
    (same : ∀ k ∈ indices, ∀ state, left k state = right k state) (state : State) :
    standaloneValidHeaderElectionD2Terms left contribution indices state =
      standaloneValidHeaderElectionD2Terms right contribution indices state := by
  induction indices generalizing state with
  | nil => rfl
  | cons k indices ih =>
    simp only [standaloneValidHeaderElectionD2Terms, same k List.mem_cons_self state]
    rw [ih (fun i member => same i (List.mem_cons_of_mem k member))]

theorem standalone_valid_header_election_d2_terms_preserves {State : Type}
    (query : StandaloneValidHeaderElectionB2Key → State → Int × State) (contribution : StandaloneValidHeaderElectionB2Key → Int → Int) (indices : List StandaloneValidHeaderElectionB2Key)
    (retains : State → State → Prop)
    (refl : ∀ state, retains state state)
    (trans : ∀ before middle after, retains before middle → retains middle after → retains before after)
    (step : ∀ k ∈ indices, ∀ state, retains state (query k state).snd) (state : State) :
    retains state (standaloneValidHeaderElectionD2Terms query contribution indices state).snd := by
  induction indices generalizing state with
  | nil => exact refl state
  | cons k indices ih =>
    have first := step k List.mem_cons_self state
    have later := ih (fun i member => step i (List.mem_cons_of_mem k member)) (query k state).snd
    exact trans state _ _ first later


end ReducibleFlow.Formal


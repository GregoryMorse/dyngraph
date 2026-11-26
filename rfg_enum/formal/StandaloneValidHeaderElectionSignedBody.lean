module
public import StandaloneValidHeaderElectionSourceBody

@[expose] public section

/-! Actual raw integer/string count body. Integer range endpoints are
normalized before enumeration; negative sizes have genuinely empty final
ranges. Zero returns before mode validation; invalid nonzero modes raise
the exact string payload. No extra source negative-size branch is added. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderElectionParseMode (mode : String) : Option ElectionMode :=
  if mode = "every" then some .every else if mode = "some" then some .some else none

def standaloneValidHeaderElectionSignedProfiles (n : Int) : List StandaloneValidHeaderElectionB2Key :=
  (List.range (n + 1).toNat).flatMap (fun ku =>
    ((List.range (n + 1).toNat).filter (fun km => decide (1 ≤ ku + km ∧ (ku + km : Nat) ≤ n))).map
      (fun km => (n.toNat, ku, km)))

theorem standalone_valid_header_election_signed_profiles_nonnegative (n : Int) (nonnegative : 0 ≤ n) :
    standaloneValidHeaderElectionSignedProfiles n = standaloneValidHeaderElectionProfiles n.toNat := by
  have endpoint : (n + 1).toNat = n.toNat + 1 := by omega
  unfold standaloneValidHeaderElectionSignedProfiles standaloneValidHeaderElectionProfiles
  rw [endpoint]
  apply congrArg (fun (rows : Nat → List StandaloneValidHeaderElectionB2Key) => (List.range (n.toNat + 1)).flatMap rows)
  funext ku
  congr 2
  funext km
  have guard : ((ku + km : Nat) : Int) ≤ n ↔ ku + km ≤ n.toNat := by omega
  simp only [guard]

theorem standalone_valid_header_election_signed_profiles_negative (n : Int) (negative : n < 0) :
    standaloneValidHeaderElectionSignedProfiles n = [] := by
  have endpoint : (n + 1).toNat = 0 := by omega
  rw [standaloneValidHeaderElectionSignedProfiles, endpoint]
  rfl

def standaloneValidHeaderElectionSignedCompute (mode : ElectionMode) (n : Int)
    (state : StandaloneValidHeaderElectionCallbackCaches) : Int × StandaloneValidHeaderElectionCallbackCaches :=
  let prepared := standaloneValidHeaderElectionPrepare mode n.toNat state
  let result := standaloneValidHeaderElectionD2Requests (fun m => prepared.ordinary.getD m 0)
    (fun m => prepared.correction.getD m 0) (standaloneValidHeaderElectionSignedProfiles n) standaloneValidHeaderElectionD2Initial
  (result.fst.sum, prepared.caches)

theorem standalone_valid_header_election_signed_compute_nonnegative (mode : ElectionMode) (n : Int) (nonnegative : 0 ≤ n)
    (state : StandaloneValidHeaderElectionCallbackCaches) :
    standaloneValidHeaderElectionSignedCompute mode n state = standaloneValidHeaderElectionCompute mode n.toNat state := by
  unfold standaloneValidHeaderElectionSignedCompute standaloneValidHeaderElectionCompute standaloneValidHeaderElectionPreparedRequests
  rw [standalone_valid_header_election_signed_profiles_nonnegative n nonnegative]

theorem standalone_valid_header_election_signed_compute_negative (mode : ElectionMode) (n : Int) (negative : n < 0)
    (state : StandaloneValidHeaderElectionCallbackCaches) :
    standaloneValidHeaderElectionSignedCompute mode n state = (0, state) := by
  rw [standaloneValidHeaderElectionSignedCompute, standalone_valid_header_election_signed_profiles_negative n negative,
    Int.toNat_eq_zero.mpr (by omega)]
  rfl

def standaloneValidHeaderElectionRawBody (n : Int) (mode : String)
    (state : StandaloneValidHeaderElectionCallbackCaches) : Except String Int × StandaloneValidHeaderElectionCallbackCaches :=
  if n = 0 then (.ok 1, state) else
    match standaloneValidHeaderElectionParseMode mode with
    | none => (.error mode, state)
    | some parsed =>
      let result := standaloneValidHeaderElectionSignedCompute parsed n state
      (.ok result.fst, result.snd)

noncomputable def standaloneValidHeaderElectionRawExpected (n : Int) (mode : String) : Except String Int :=
  if n = 0 then .ok 1 else
    match standaloneValidHeaderElectionParseMode mode with
    | none => .error mode
    | some parsed => .ok (if n < 0 then 0 else (ElectionGraphNumber parsed n.toNat : Int))

theorem standalone_valid_header_election_raw_body_models (n : Int) (mode : String)
    (state : StandaloneValidHeaderElectionCallbackCaches) (models : StandaloneValidHeaderElectionCallbackModels state) :
    (standaloneValidHeaderElectionRawBody n mode state).fst = standaloneValidHeaderElectionRawExpected n mode ∧
      StandaloneValidHeaderElectionCallbackModels (standaloneValidHeaderElectionRawBody n mode state).snd := by
  by_cases empty : n = 0
  · simp only [standaloneValidHeaderElectionRawBody, standaloneValidHeaderElectionRawExpected, empty, ite_true]
    exact ⟨True.intro, models⟩
  · simp only [standaloneValidHeaderElectionRawBody, standaloneValidHeaderElectionRawExpected, empty, ite_false]
    cases parsed : standaloneValidHeaderElectionParseMode mode with
    | none => exact ⟨rfl, models⟩
    | some value =>
      dsimp only
      by_cases negative : n < 0
      · rw [standalone_valid_header_election_signed_compute_negative value n negative state, ite_eq_left negative]
        exact ⟨rfl, models⟩
      · rw [standalone_valid_header_election_signed_compute_nonnegative value n (by omega) state, ite_eq_right negative]
        have result := standalone_valid_header_election_compute_models value n.toNat (by omega) state models
        exact ⟨congrArg Except.ok result.1, result.2⟩

theorem standalone_valid_header_election_raw_body_zero (mode : String)
    (state : StandaloneValidHeaderElectionCallbackCaches) : standaloneValidHeaderElectionRawBody 0 mode state = (.ok 1, state) := rfl

theorem standalone_valid_header_election_raw_body_invalid (n : Int) (nonzero : n ≠ 0) (mode : String)
    (invalid : standaloneValidHeaderElectionParseMode mode = none) (state : StandaloneValidHeaderElectionCallbackCaches) :
    standaloneValidHeaderElectionRawBody n mode state = (.error mode, state) := by
  rw [standaloneValidHeaderElectionRawBody, ite_eq_right nonzero, invalid]

theorem standalone_valid_header_election_raw_body_negative (n : Int) (negative : n < 0) (mode : String) (parsed : ElectionMode)
    (valid : standaloneValidHeaderElectionParseMode mode = some parsed) (state : StandaloneValidHeaderElectionCallbackCaches) :
    standaloneValidHeaderElectionRawBody n mode state = (.ok 0, state) := by
  rw [standaloneValidHeaderElectionRawBody, ite_eq_right (by omega), valid]
  dsimp only
  rw [standalone_valid_header_election_signed_compute_negative parsed n negative state]

end ReducibleFlow.Formal


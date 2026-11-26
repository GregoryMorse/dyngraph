module
public import StandaloneValidHeaderScalarTerms
public import SignedColoredPartitionArithmetic

@[expose] public section

/-! Actual nested B2 keys and row order: unmarked child BEFORE marked
child for each m. Lexical c/ch readers remain signed. The model is the
original weighted finite colored-partition family, not this evaluator. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderElectionB2Key := Nat × Nat × Nat
abbrev StandaloneValidHeaderElectionB2Memo := StandaloneValidHeaderScalarMemo StandaloneValidHeaderElectionB2Key

noncomputable def standaloneValidHeaderElectionB2Value (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) : Int :=
  SignedColoredPartitionNumber ordinary correction key.fst key.snd.fst key.snd.snd

def StandaloneValidHeaderElectionB2Models (ordinary correction : Nat → Int)
    (memo : StandaloneValidHeaderElectionB2Memo) : Prop :=
  StandaloneValidHeaderScalarModels (standaloneValidHeaderElectionB2Value ordinary correction) memo

def standaloneValidHeaderElectionB2Row (ordinary correction : Nat → Int)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionB2Memo → Int × StandaloneValidHeaderElectionB2Memo)
    (key : StandaloneValidHeaderElectionB2Key) (m : Nat) (memo : StandaloneValidHeaderElectionB2Memo) : Int × StandaloneValidHeaderElectionB2Memo :=
  let w := (Binomial (key.fst - 1) (m - 1) : Int)
  let unmarked := if 0 < key.snd.fst then
    let result := child (key.fst - m, key.snd.fst - 1, key.snd.snd) memo
    (w * ordinary m * result.fst, result.snd)
    else (0, memo)
  let marked := if 0 < key.snd.snd then
    let result := child (key.fst - m, key.snd.fst, key.snd.snd - 1) unmarked.snd
    (w * correction m * result.fst, result.snd)
    else (0, unmarked.snd)
  (unmarked.fst + marked.fst, marked.snd)

noncomputable def standaloneValidHeaderElectionB2Term (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (m : Nat) : Int :=
  (if 0 < key.snd.fst then (Binomial (key.fst - 1) (m - 1) : Int) * ordinary m *
    SignedColoredPartitionNumber ordinary correction (key.fst - m) (key.snd.fst - 1) key.snd.snd else 0) +
  (if 0 < key.snd.snd then (Binomial (key.fst - 1) (m - 1) : Int) * correction m *
    SignedColoredPartitionNumber ordinary correction (key.fst - m) key.snd.fst (key.snd.snd - 1) else 0)

theorem standalone_valid_header_election_b2_row_models (ordinary correction : Nat → Int)
    (key : StandaloneValidHeaderElectionB2Key) (m : Nat) (positive : 0 < m)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionB2Memo → Int × StandaloneValidHeaderElectionB2Memo)
    (callback : ∀ next, next.fst < key.fst → ∀ state, StandaloneValidHeaderElectionB2Models ordinary correction state →
      (child next state).fst = standaloneValidHeaderElectionB2Value ordinary correction next ∧
        StandaloneValidHeaderElectionB2Models ordinary correction (child next state).snd)
    (memo : StandaloneValidHeaderElectionB2Memo) (models : StandaloneValidHeaderElectionB2Models ordinary correction memo)
    (size : 0 < key.fst) :
    (standaloneValidHeaderElectionB2Row ordinary correction child key m memo).fst =
        standaloneValidHeaderElectionB2Term ordinary correction key m ∧
      StandaloneValidHeaderElectionB2Models ordinary correction (standaloneValidHeaderElectionB2Row ordinary correction child key m memo).snd := by
  have first : (if 0 < key.snd.fst then
      let result := child (key.fst - m, key.snd.fst - 1, key.snd.snd) memo
      ((Binomial (key.fst - 1) (m - 1) : Int) * ordinary m * result.fst, result.snd)
      else (0, memo)).fst =
        (if 0 < key.snd.fst then (Binomial (key.fst - 1) (m - 1) : Int) * ordinary m *
          SignedColoredPartitionNumber ordinary correction (key.fst - m) (key.snd.fst - 1) key.snd.snd else 0) ∧
      StandaloneValidHeaderElectionB2Models ordinary correction (if 0 < key.snd.fst then
        let result := child (key.fst - m, key.snd.fst - 1, key.snd.snd) memo
        ((Binomial (key.fst - 1) (m - 1) : Int) * ordinary m * result.fst, result.snd)
        else (0, memo)).snd := by
    by_cases active : 0 < key.snd.fst
    · simp only [ite_eq_left active]
      have result := callback (key.fst - m, key.snd.fst - 1, key.snd.snd) (by dsimp only; omega) memo models
      exact ⟨by rw [result.1]; rfl, result.2⟩
    · simp only [ite_eq_right active]
      exact ⟨True.intro, models⟩
  unfold standaloneValidHeaderElectionB2Row standaloneValidHeaderElectionB2Term
  dsimp only
  by_cases active : 0 < key.snd.snd
  · rw [ite_eq_left active, ite_eq_left active]
    have result := callback (key.fst - m, key.snd.fst, key.snd.snd - 1) (by dsimp only; omega) _ first.2
    dsimp only
    rw [result.1, first.1]
    exact ⟨rfl, result.2⟩
  · rw [ite_eq_right active, ite_eq_right active]
    dsimp only
    rw [first.1]
    exact ⟨rfl, first.2⟩

theorem standalone_valid_header_election_b2_row_congr (ordinary correction : Nat → Int)
    (left right : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionB2Memo → Int × StandaloneValidHeaderElectionB2Memo)
    (key : StandaloneValidHeaderElectionB2Key) (m : Nat)
    (same : ∀ next, next.fst = key.fst - m → ∀ state, left next state = right next state)
    (memo : StandaloneValidHeaderElectionB2Memo) :
    standaloneValidHeaderElectionB2Row ordinary correction left key m memo =
      standaloneValidHeaderElectionB2Row ordinary correction right key m memo := by
  unfold standaloneValidHeaderElectionB2Row
  simp only [same (key.fst - m, key.snd.fst - 1, key.snd.snd) rfl,
    same (key.fst - m, key.snd.fst, key.snd.snd - 1) rfl]

theorem standalone_valid_header_election_b2_row_sum (ordinary correction : Nat → Int) (n ku km : Nat) :
    ((List.range' 1 (n + 1)).map (standaloneValidHeaderElectionB2Term ordinary correction (n + 1, ku, km))).sum =
      SignedColoredPartitionNumber ordinary correction (n + 1) ku km := by
  rw [signed_colored_partition_number_recurrence, standalone_cfg_prefix_as_range, List.range'_eq_map_range, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def, standaloneValidHeaderElectionB2Term, Nat.add_comm 1,
    Nat.add_sub_cancel, Nat.add_sub_add_right]
  by_cases first : 0 < ku <;> by_cases second : 0 < km
  · rw [ite_eq_left first, ite_eq_left second, ite_eq_left first, ite_eq_left second, Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  · rw [ite_eq_left first, ite_eq_right second, ite_eq_left first, ite_eq_right second, Int.add_zero, Int.add_zero, Int.mul_assoc]
  · rw [ite_eq_right first, ite_eq_left second, ite_eq_right first, ite_eq_left second, Int.zero_add, Int.zero_add, Int.mul_assoc]
  · rw [ite_eq_right first, ite_eq_right second, ite_eq_right first, ite_eq_right second, Int.add_zero, Int.mul_zero]

theorem standalone_valid_header_election_b2_row_retains (ordinary correction : Nat → Int)
    (child : StandaloneValidHeaderElectionB2Key → StandaloneValidHeaderElectionB2Memo → Int × StandaloneValidHeaderElectionB2Memo)
    (key : StandaloneValidHeaderElectionB2Key) (m : Nat)
    (keeps : ∀ next state, StandaloneValidHeaderScalarRetains state (child next state).snd)
    (memo : StandaloneValidHeaderElectionB2Memo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderElectionB2Row ordinary correction child key m memo).snd := by
  unfold standaloneValidHeaderElectionB2Row
  by_cases first : 0 < key.snd.fst <;> by_cases second : 0 < key.snd.snd
  · simp only [ite_eq_left first, ite_eq_left second]
    exact standalone_valid_header_scalar_retains_trans memo _ _ (keeps _ memo) (keeps _ _)
  · simp only [ite_eq_left first, ite_eq_right second]
    exact keeps _ memo
  · simp only [ite_eq_right first, ite_eq_left second]
    exact keeps _ memo
  · simp only [ite_eq_right first, ite_eq_right second]
    exact standalone_valid_header_scalar_retains_refl memo

end ReducibleFlow.Formal


module
public import StandaloneValidHeaderLambdaMemo

@[expose] public section

/-! Arbitrary cold/warm request histories for the TWO actual recursive
OWN helper caches. These are reused directly by the later strong helper. -/
namespace ReducibleFlow.Formal

universe u
def standaloneValidHeaderScalarRequests {K : Type u}
    (query : K → StandaloneValidHeaderScalarMemo K → Int × StandaloneValidHeaderScalarMemo K) :
    List K → StandaloneValidHeaderScalarMemo K → List Int × StandaloneValidHeaderScalarMemo K
  | [], memo => ([], memo)
  | key :: keys, memo =>
    let first := query key memo
    let later := standaloneValidHeaderScalarRequests query keys first.snd
    (first.fst :: later.fst, later.snd)

theorem standalone_valid_header_scalar_requests_models {K : Type u} (value : K → Int)
    (query : K → StandaloneValidHeaderScalarMemo K → Int × StandaloneValidHeaderScalarMemo K)
    (correct : ∀ key memo, StandaloneValidHeaderScalarModels value memo →
      (query key memo).fst = value key ∧ StandaloneValidHeaderScalarModels value (query key memo).snd)
    (keys : List K) (memo : StandaloneValidHeaderScalarMemo K) (models : StandaloneValidHeaderScalarModels value memo) :
    (standaloneValidHeaderScalarRequests query keys memo).fst = keys.map value ∧
      StandaloneValidHeaderScalarModels value (standaloneValidHeaderScalarRequests query keys memo).snd := by
  induction keys generalizing memo with
  | nil => exact ⟨rfl, models⟩
  | cons key keys ih =>
    have first := correct key memo models
    have later := ih _ first.2
    constructor
    · change (query key memo).fst :: (standaloneValidHeaderScalarRequests query keys _).fst = _
      rw [first.1, later.1]
      rfl
    · exact later.2

theorem standalone_valid_header_scalar_requests_retains {K : Type u}
    (query : K → StandaloneValidHeaderScalarMemo K → Int × StandaloneValidHeaderScalarMemo K)
    (keeps : ∀ key memo, StandaloneValidHeaderScalarRetains memo (query key memo).snd)
    (keys : List K) (memo : StandaloneValidHeaderScalarMemo K) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderScalarRequests query keys memo).snd := by
  induction keys generalizing memo with
  | nil => exact standalone_valid_header_scalar_retains_refl memo
  | cons key keys ih => exact standalone_valid_header_scalar_retains_trans memo _ _ (keeps key memo) (ih _)

theorem standalone_valid_header_scalar_requests_present {K : Type u} [BEq K] [LawfulBEq K]
    (query : K → StandaloneValidHeaderScalarMemo K → Int × StandaloneValidHeaderScalarMemo K)
    (keeps : ∀ key memo, StandaloneValidHeaderScalarRetains memo (query key memo).snd)
    (parent : ∀ key memo, (query key memo).snd.lookup key = some (query key memo).fst)
    (keys : List K) (memo : StandaloneValidHeaderScalarMemo K) (key : K) (member : key ∈ keys) :
    key ∈ (standaloneValidHeaderScalarRequests query keys memo).snd.map Prod.fst := by
  induction keys generalizing memo with
  | nil => cases member
  | cons head keys ih =>
    rcases List.mem_cons.mp member with same | later
    · subst head
      obtain ⟨before, after, shaped, _⟩ := List.lookup_eq_some_iff.mp (parent key memo)
      have present : key ∈ (query key memo).snd.map Prod.fst := by
        apply List.mem_map.mpr
        refine ⟨(key, (query key memo).fst), ?_, rfl⟩
        rw [shaped]
        simp
      exact standalone_valid_header_scalar_requests_retains query keeps keys _ key present
    · exact ih (query head memo).snd later

theorem standalone_valid_header_scalar_requests_lookup {K : Type u} [BEq K] [LawfulBEq K]
    (value : K → Int) (query : K → StandaloneValidHeaderScalarMemo K → Int × StandaloneValidHeaderScalarMemo K)
    (correct : ∀ key memo, StandaloneValidHeaderScalarModels value memo →
      (query key memo).fst = value key ∧ StandaloneValidHeaderScalarModels value (query key memo).snd)
    (keeps : ∀ key memo, StandaloneValidHeaderScalarRetains memo (query key memo).snd)
    (parent : ∀ key memo, (query key memo).snd.lookup key = some (query key memo).fst)
    (keys : List K) (memo : StandaloneValidHeaderScalarMemo K) (models : StandaloneValidHeaderScalarModels value memo)
    (key : K) (member : key ∈ keys) :
    (standaloneValidHeaderScalarRequests query keys memo).snd.lookup key = some (value key) := by
  have final := (standalone_valid_header_scalar_requests_models value query correct keys memo models).2
  have present := standalone_valid_header_scalar_requests_present query keeps parent keys memo key member
  cases found : (standaloneValidHeaderScalarRequests query keys memo).snd.lookup key with
  | some result => exact congrArg some (standalone_valid_header_scalar_lookup value _ final key result found)
  | none =>
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp present
    have different := (List.lookup_eq_none_iff.mp found) entry inside
    rw [same] at different
    simp only [bne_self_eq_false] at different
    cases different

def standaloneValidHeaderItildaRequests := standaloneValidHeaderScalarRequests standaloneValidHeaderItildaQuery

def standaloneValidHeaderLambdaRequests := standaloneValidHeaderScalarRequests
  (fun key : Nat × Nat => standaloneValidHeaderLambdaQuery key.fst key.snd)

theorem standalone_valid_header_itilda_history_models (keys : List Nat) (memo : StandaloneValidHeaderItildaMemo)
    (models : StandaloneValidHeaderItildaModels memo) :
    (standaloneValidHeaderItildaRequests keys memo).fst = keys.map standaloneValidHeaderItildaValue ∧
      StandaloneValidHeaderItildaModels (standaloneValidHeaderItildaRequests keys memo).snd :=
  standalone_valid_header_scalar_requests_models _ _ standalone_valid_header_itilda_query_models keys memo models

theorem standalone_valid_header_lambda_history_models (keys : List (Nat × Nat)) (memo : StandaloneValidHeaderLambdaMemo)
    (models : StandaloneValidHeaderLambdaModels memo) :
    (standaloneValidHeaderLambdaRequests keys memo).fst = keys.map standaloneValidHeaderLambdaValue ∧
      StandaloneValidHeaderLambdaModels (standaloneValidHeaderLambdaRequests keys memo).snd :=
  standalone_valid_header_scalar_requests_models _ _ (fun key => standalone_valid_header_lambda_query_models key.fst key.snd) keys memo models

theorem standalone_valid_header_itilda_cold_history (keys : List Nat) :
    (standaloneValidHeaderItildaRequests keys []).fst = keys.map standaloneValidHeaderItildaValue ∧
      StandaloneValidHeaderItildaModels (standaloneValidHeaderItildaRequests keys []).snd :=
  standalone_valid_header_itilda_history_models keys [] (standalone_valid_header_scalar_empty_models _)

theorem standalone_valid_header_lambda_cold_history (keys : List (Nat × Nat)) :
    (standaloneValidHeaderLambdaRequests keys []).fst = keys.map standaloneValidHeaderLambdaValue ∧
      StandaloneValidHeaderLambdaModels (standaloneValidHeaderLambdaRequests keys []).snd :=
  standalone_valid_header_lambda_history_models keys [] (standalone_valid_header_scalar_empty_models _)

theorem standalone_valid_header_itilda_history_lookup (keys : List Nat) (memo : StandaloneValidHeaderItildaMemo)
    (models : StandaloneValidHeaderItildaModels memo) (key : Nat) (member : key ∈ keys) :
    (standaloneValidHeaderItildaRequests keys memo).snd.lookup key = some (standaloneValidHeaderItildaValue key) :=
  standalone_valid_header_scalar_requests_lookup _ _ standalone_valid_header_itilda_query_models
    standalone_valid_header_itilda_query_retains standalone_valid_header_itilda_query_parent keys memo models key member

theorem standalone_valid_header_lambda_history_lookup (keys : List (Nat × Nat)) (memo : StandaloneValidHeaderLambdaMemo)
    (models : StandaloneValidHeaderLambdaModels memo) (key : Nat × Nat) (member : key ∈ keys) :
    (standaloneValidHeaderLambdaRequests keys memo).snd.lookup key = some (standaloneValidHeaderLambdaValue key) :=
  standalone_valid_header_scalar_requests_lookup standaloneValidHeaderLambdaValue
    (fun pair : Nat × Nat => standaloneValidHeaderLambdaQuery pair.fst pair.snd)
    (fun pair => standalone_valid_header_lambda_query_models pair.fst pair.snd)
    (fun pair => standalone_valid_header_lambda_query_retains pair.fst pair.snd)
    (fun pair => standalone_valid_header_lambda_query_parent pair.fst pair.snd) keys memo models key member

theorem standalone_valid_header_itilda_zero_cold : standaloneValidHeaderItildaQuery 0 [] = (1, [(0, 1)]) := rfl

theorem standalone_valid_header_lambda_zero_cold (m : Nat) :
    standaloneValidHeaderLambdaQuery m 0 [] = (1, [((m, 0), 1)]) := rfl

end ReducibleFlow.Formal


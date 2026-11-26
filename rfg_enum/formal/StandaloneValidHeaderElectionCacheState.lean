module
public import StandaloneValidHeaderElectionSignedBody

@[expose] public section

/-! Literal unbounded own count cache on integer-size/string-mode keys.
Only successful results are cached; zero succeeds even for an invalid mode.
Both the own count model and existing persistent callback models are derived. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderElectionCountKey := Int × String
abbrev StandaloneValidHeaderElectionCountMemo := StandaloneValidHeaderScalarMemo StandaloneValidHeaderElectionCountKey
abbrev StandaloneValidHeaderElectionCountCaches := StandaloneValidHeaderElectionCountMemo × StandaloneValidHeaderElectionCallbackCaches

noncomputable def standaloneValidHeaderElectionCountValue (key : StandaloneValidHeaderElectionCountKey) : Int :=
  (standaloneValidHeaderElectionRawExpected key.fst key.snd).toOption.getD 0

def StandaloneValidHeaderElectionCountMemoModels (memo : StandaloneValidHeaderElectionCountMemo) : Prop :=
  StandaloneValidHeaderScalarModels standaloneValidHeaderElectionCountValue memo ∧
    ∀ entry ∈ memo, standaloneValidHeaderElectionRawExpected entry.fst.fst entry.fst.snd = .ok entry.snd

def StandaloneValidHeaderElectionCountCachesModels (caches : StandaloneValidHeaderElectionCountCaches) : Prop :=
  StandaloneValidHeaderElectionCountMemoModels caches.fst ∧ StandaloneValidHeaderElectionCallbackModels caches.snd

theorem standalone_valid_header_election_count_empty_models :
    StandaloneValidHeaderElectionCountMemoModels [] :=
  ⟨standalone_valid_header_scalar_empty_models _, fun _ member => by cases member⟩

def standaloneValidHeaderElectionCountInitial : StandaloneValidHeaderElectionCountCaches :=
  ([], standaloneValidHeaderElectionCallbackInitial)

theorem standalone_valid_header_election_count_initial_models :
    StandaloneValidHeaderElectionCountCachesModels standaloneValidHeaderElectionCountInitial :=
  ⟨standalone_valid_header_election_count_empty_models, standalone_valid_header_election_callback_initial_models⟩

theorem standalone_valid_header_election_count_memo_lookup (memo : StandaloneValidHeaderElectionCountMemo)
    (models : StandaloneValidHeaderElectionCountMemoModels memo) (key : StandaloneValidHeaderElectionCountKey)
    (value : Int) (found : memo.lookup key = some value) :
    standaloneValidHeaderElectionRawExpected key.fst key.snd = .ok value := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp found
  exact models.2 (key, value) (by rw [same]; simp)

theorem standalone_valid_header_election_count_store_models (memo : StandaloneValidHeaderElectionCountMemo)
    (models : StandaloneValidHeaderElectionCountMemoModels memo) (key : StandaloneValidHeaderElectionCountKey)
    (value : Int) (correct : standaloneValidHeaderElectionRawExpected key.fst key.snd = .ok value) :
    StandaloneValidHeaderElectionCountMemoModels (standaloneValidHeaderScalarStore key value memo) := by
  constructor
  · exact standalone_valid_header_scalar_store_models _ memo models.1 key value (by rw [standaloneValidHeaderElectionCountValue, correct]; rfl)
  · intro entry member
    rcases List.mem_cons.mp member with same | old
    · subst entry; exact correct
    · exact models.2 entry (List.mem_filter.mp old).1

end ReducibleFlow.Formal


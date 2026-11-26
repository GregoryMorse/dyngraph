module
public import StandaloneValidHeaderTwoCoupledPersistence

@[expose] public section

/-! All-order original count/named native queries of actual SIX-state
TWO execution. Raw root assertion failure remains distinct from public
n<2 ValueError dispatch and the separate full programme interfaces. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_two_coupled_source_native (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    (standaloneValidHeaderTwoCoupledSourceQuery key caches).fst = some (compactTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) := by
  rw [compact_two_header_mass_exact]
  exact (standalone_valid_header_two_coupled_source_query_models key positive orderedRoots ordered caches models).1

theorem standalone_valid_header_two_coupled_source_cold_native (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd) :
    (standaloneValidHeaderTwoCoupledSourceQuery key ([], [], [], [], [], [])).fst = some (compactTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) :=
  standalone_valid_header_two_coupled_source_native key positive orderedRoots ordered ([], [], [], [], [], []) standalone_valid_header_two_coupled_empty_models

theorem standalone_valid_header_two_coupled_source_cold_history_native_lookup (keys : List StandaloneValidHeaderTwoKey)
    (domain : ∀ key ∈ keys, 0 < key.fst ∧ key.fst ≤ key.snd.fst ∧ sortedMassList key.snd.snd = key.snd.snd)
    (key : StandaloneValidHeaderTwoKey) (member : key ∈ keys) :
    (standaloneValidHeaderTwoCoupledSourceRequests keys ([], [], [], [], [], [])).snd.fst.lookup key =
      some (compactTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) := by
  rw [compact_two_header_mass_exact]
  exact standalone_valid_header_two_coupled_source_cold_history_lookup keys domain key member

theorem standalone_valid_header_two_coupled_fresh_zero_root_error (query : StandaloneValidHeaderTwoCoupledQuery)
    (b : Nat) (ordinary : List Nat) (caches : StandaloneValidHeaderTwoCoupledCaches) :
    standaloneValidHeaderTwoCoupledFresh query (0, b, ordinary) caches = (none, caches) := by
  simp [standaloneValidHeaderTwoCoupledFresh]

end ReducibleFlow.Formal


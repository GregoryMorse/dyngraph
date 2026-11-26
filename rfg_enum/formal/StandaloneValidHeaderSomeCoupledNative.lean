module
public import StandaloneValidHeaderSomeCoupledPersistence

@[expose] public section

/-! All-order original count and named native interfaces of the actual
coupled SOME scalar execution. Raw [] error is distinct from the public
strong-header frontend's separate n=0 empty-unit dispatch. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_some_coupled_source_native (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    (standaloneValidHeaderSomeCoupledSourceQuery weights caches).fst = some (compactHeaderMass weights : Int) := by
  rw [executable_header_mass_exact]
  exact (standalone_valid_header_some_coupled_source_query_models weights nonempty ordered caches models).1

theorem standalone_valid_header_some_coupled_source_cold_native (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    (standaloneValidHeaderSomeCoupledSourceQuery weights ([], [], [])).fst = some (compactHeaderMass weights : Int) :=
  standalone_valid_header_some_coupled_source_native weights nonempty ordered ([], [], []) standalone_valid_header_some_coupled_empty_models

theorem standalone_valid_header_some_coupled_source_cold_history_native_lookup (words : List (List Nat))
    (domain : ∀ word ∈ words, 0 < word.length ∧ sortedMassList word = word)
    (key : List Nat) (member : key ∈ words) :
    (standaloneValidHeaderSomeCoupledSourceRequests words ([], [], [])).snd.fst.lookup key =
      some (compactHeaderMass key : Int) := by
  rw [executable_header_mass_exact]
  exact standalone_valid_header_some_coupled_source_cold_history_lookup words domain key member

theorem standalone_valid_header_some_coupled_source_cold_singleton (mass : Nat) :
    standaloneValidHeaderSomeCoupledSourceQuery [mass] ([], [], []) = (some 1, ([([mass], 1)], [], [])) := rfl

end ReducibleFlow.Formal


module
public import StandaloneValidHeaderSomeCoupledNative
public import StandaloneValidHeaderTwoCoupledNative

@[expose] public section

/-! SEVEN actual kernel caches with ONE ordinary assembly/block pair
shared by SOME and TWO. Projection/update wrappers never duplicate it. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderSharedCaches := StandaloneValidHeaderSomeMemo × StandaloneValidHeaderTwoCoupledCaches

def StandaloneValidHeaderSharedModels (caches : StandaloneValidHeaderSharedCaches) : Prop :=
  StandaloneValidHeaderSomeMemoModels caches.fst ∧ StandaloneValidHeaderTwoCoupledModels caches.snd

def standaloneValidHeaderSharedSomeState (caches : StandaloneValidHeaderSharedCaches) : StandaloneValidHeaderSomeCoupledCaches :=
  (caches.fst, caches.snd.snd.snd.snd.snd)

def standaloneValidHeaderSharedSomeUpdate (caches : StandaloneValidHeaderSharedCaches)
    (changed : StandaloneValidHeaderSomeCoupledCaches) : StandaloneValidHeaderSharedCaches :=
  (changed.fst, caches.snd.fst, caches.snd.snd.fst, caches.snd.snd.snd.fst, caches.snd.snd.snd.snd.fst, changed.snd)

theorem standalone_valid_header_shared_empty_models : StandaloneValidHeaderSharedModels ([], [], [], [], [], [], []) :=
  ⟨standalone_valid_header_some_memo_empty_models, standalone_valid_header_two_coupled_empty_models⟩

theorem standalone_valid_header_shared_some_state_models (caches : StandaloneValidHeaderSharedCaches)
    (models : StandaloneValidHeaderSharedModels caches) :
    StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSharedSomeState caches) :=
  ⟨models.1, models.2.2.2.2.2⟩

theorem standalone_valid_header_shared_some_update_models (caches : StandaloneValidHeaderSharedCaches)
    (models : StandaloneValidHeaderSharedModels caches) (changed : StandaloneValidHeaderSomeCoupledCaches)
    (valid : StandaloneValidHeaderSomeCoupledModels changed) :
    StandaloneValidHeaderSharedModels (standaloneValidHeaderSharedSomeUpdate caches changed) :=
  ⟨valid.1, models.2.1, models.2.2.1, models.2.2.2.1, models.2.2.2.2.1, valid.2⟩

def standaloneValidHeaderSharedSomeQuery (weights : List Nat) (caches : StandaloneValidHeaderSharedCaches) :
    Option Int × StandaloneValidHeaderSharedCaches :=
  let result := standaloneValidHeaderSomeCoupledSourceQuery weights (standaloneValidHeaderSharedSomeState caches)
  (result.fst, standaloneValidHeaderSharedSomeUpdate caches result.snd)

def standaloneValidHeaderSharedTwoQuery (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderSharedCaches) :
    Option Int × StandaloneValidHeaderSharedCaches :=
  let result := standaloneValidHeaderTwoCoupledSourceQuery key caches.snd
  (result.fst, (caches.fst, result.snd))

theorem standalone_valid_header_shared_some_query_models (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderSharedSomeQuery weights caches).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderSharedSomeQuery weights caches).snd := by
  have result := standalone_valid_header_some_coupled_source_query_models weights nonempty ordered
    (standaloneValidHeaderSharedSomeState caches) (standalone_valid_header_shared_some_state_models caches models)
  exact ⟨result.1, standalone_valid_header_shared_some_update_models caches models _ result.2⟩

theorem standalone_valid_header_shared_two_query_models (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderSharedCaches) (models : StandaloneValidHeaderSharedModels caches) :
    (standaloneValidHeaderSharedTwoQuery key caches).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderSharedModels (standaloneValidHeaderSharedTwoQuery key caches).snd := by
  have result := standalone_valid_header_two_coupled_source_query_models key positive orderedRoots ordered caches.snd models.2
  exact ⟨result.1, models.1, result.2⟩

theorem standalone_valid_header_shared_some_preserves_other_caches (weights : List Nat) (caches : StandaloneValidHeaderSharedCaches) :
    (standaloneValidHeaderSharedSomeQuery weights caches).snd.snd.fst = caches.snd.fst ∧
    (standaloneValidHeaderSharedSomeQuery weights caches).snd.snd.snd.fst = caches.snd.snd.fst ∧
    (standaloneValidHeaderSharedSomeQuery weights caches).snd.snd.snd.snd.fst = caches.snd.snd.snd.fst ∧
    (standaloneValidHeaderSharedSomeQuery weights caches).snd.snd.snd.snd.snd.fst = caches.snd.snd.snd.snd.fst :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem standalone_valid_header_shared_two_preserves_some_cache (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderSharedCaches) :
    (standaloneValidHeaderSharedTwoQuery key caches).snd.fst = caches.fst := rfl

theorem standalone_valid_header_shared_some_updates_THE_shared_assembly_pair (weights : List Nat) (caches : StandaloneValidHeaderSharedCaches) :
    (standaloneValidHeaderSharedSomeQuery weights caches).snd.snd.snd.snd.snd.snd =
      (standaloneValidHeaderSomeCoupledSourceQuery weights (standaloneValidHeaderSharedSomeState caches)).snd.snd := rfl

theorem standalone_valid_header_shared_two_updates_THE_shared_assembly_pair (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderSharedCaches) :
    (standaloneValidHeaderSharedTwoQuery key caches).snd.snd.snd.snd.snd.snd =
      (standaloneValidHeaderTwoCoupledSourceQuery key caches.snd).snd.snd.snd.snd.snd := rfl

end ReducibleFlow.Formal


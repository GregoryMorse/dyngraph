module
public import StandaloneValidHeaderTwoCoupledCongruence

@[expose] public section

/-! TWO own scalar memo with actual terminal and twoassembler helper
execution and ALL SIX states. Only successful scalar returns are stored. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoCoupledFuel : Nat → StandaloneValidHeaderTwoCoupledQuery
  | 0, key, caches => (caches.fst.lookup key, caches)
  | fuel + 1, key, caches =>
    match caches.fst.lookup key with
    | some value => (some value, caches)
    | none =>
      let fresh := standaloneValidHeaderTwoCoupledFresh (standaloneValidHeaderTwoCoupledFuel fuel) key caches
      match fresh.fst with
      | none => (none, fresh.snd)
      | some value => (some value, (standaloneValidHeaderTwoMemoStore key value fresh.snd.fst, fresh.snd.snd))

theorem standalone_valid_header_two_coupled_fuel_models (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (enough : key.snd.snd.length < fuel) (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst)
    (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    (standaloneValidHeaderTwoCoupledFuel fuel key caches).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledFuel fuel key caches).snd := by
  induction fuel generalizing key caches with
  | zero => omega
  | succ fuel ih =>
    cases found : caches.fst.lookup key with
    | some value =>
      have correct := standalone_valid_header_two_memo_lookup caches.fst models.1 key value found
      simp only [standaloneValidHeaderTwoCoupledFuel, found]
      exact ⟨congrArg some correct, models⟩
    | none =>
      have callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length (standaloneValidHeaderTwoCoupledFuel fuel) := by
        intro word smaller childPositive childOrdered sorted current valid
        exact ih word (by omega) childPositive childOrdered sorted current valid
      have fresh := standalone_valid_header_two_coupled_fresh_models (standaloneValidHeaderTwoCoupledFuel fuel)
        key positive orderedRoots ordered callback caches models
      rw [standaloneValidHeaderTwoCoupledFuel, found]
      dsimp only
      rw [fresh.1]
      exact ⟨rfl, standalone_valid_header_two_memo_store_models _ fresh.2.1 key _ positive orderedRoots ordered rfl, fresh.2.2⟩

theorem standalone_valid_header_two_coupled_cache_hit (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (value : Int) (found : caches.fst.lookup key = some value) :
    standaloneValidHeaderTwoCoupledFuel fuel key caches = (some value, caches) := by
  cases fuel <;> simp only [standaloneValidHeaderTwoCoupledFuel, found]

theorem standalone_valid_header_two_coupled_parent_present (fuel : Nat) (key : StandaloneValidHeaderTwoKey)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (value : Int)
    (success : (standaloneValidHeaderTwoCoupledFuel fuel key caches).fst = some value) :
    (standaloneValidHeaderTwoCoupledFuel fuel key caches).snd.fst.lookup key = some value := by
  cases fuel with
  | zero => exact success
  | succ fuel =>
    cases found : caches.fst.lookup key with
    | some stored => simp only [standaloneValidHeaderTwoCoupledFuel, found] at success ⊢; exact success
    | none =>
      simp only [standaloneValidHeaderTwoCoupledFuel, found] at success ⊢
      cases fresh : (standaloneValidHeaderTwoCoupledFresh (standaloneValidHeaderTwoCoupledFuel fuel) key caches).fst with
      | none => simp only [fresh] at success; cases success
      | some stored =>
        simp only [fresh] at success ⊢
        exact (standalone_valid_header_two_memo_store_getter _ key stored).trans success

theorem standalone_valid_header_two_coupled_fuel_stable (fuel other : Nat) (key : StandaloneValidHeaderTwoKey)
    (enough : key.snd.snd.length < fuel) (otherEnough : key.snd.snd.length < other)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    standaloneValidHeaderTwoCoupledFuel fuel key caches = standaloneValidHeaderTwoCoupledFuel other key caches := by
  induction fuel generalizing other key caches with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      cases found : caches.fst.lookup key with
      | some value => simp only [standaloneValidHeaderTwoCoupledFuel, found]
      | none =>
        have callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length (standaloneValidHeaderTwoCoupledFuel fuel) := by
          intro child smaller childPositive childOrdered sorted current valid
          exact standalone_valid_header_two_coupled_fuel_models fuel child (by omega) childPositive childOrdered sorted current valid
        have same := standalone_valid_header_two_coupled_fresh_congr (standaloneValidHeaderTwoCoupledFuel fuel)
          (standaloneValidHeaderTwoCoupledFuel other) key positive orderedRoots ordered callback (by
            intro entry member proper current valid
            have strict := standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member proper
            have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
            exact ih other entry.fst (by omega) (by omega) roots.1 roots.2
              (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) current valid) caches models
        simp only [standaloneValidHeaderTwoCoupledFuel, found, same]

def standaloneValidHeaderTwoCoupledSourceQuery (key : StandaloneValidHeaderTwoKey) (caches : StandaloneValidHeaderTwoCoupledCaches) :
    Option Int × StandaloneValidHeaderTwoCoupledCaches :=
  standaloneValidHeaderTwoCoupledFuel (key.snd.snd.length + 1) key caches

theorem standalone_valid_header_two_coupled_source_query_models (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    (standaloneValidHeaderTwoCoupledSourceQuery key caches).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledSourceQuery key caches).snd :=
  standalone_valid_header_two_coupled_fuel_models _ key (by omega) positive orderedRoots ordered caches models

theorem standalone_valid_header_two_coupled_source_cold_count (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd) :
    (standaloneValidHeaderTwoCoupledSourceQuery key ([], [], [], [], [], [])).fst = some (listTwoHeaderMass key.fst key.snd.fst key.snd.snd : Int) ∧
      StandaloneValidHeaderTwoCoupledModels (standaloneValidHeaderTwoCoupledSourceQuery key ([], [], [], [], [], [])).snd :=
  standalone_valid_header_two_coupled_source_query_models key positive orderedRoots ordered ([], [], [], [], [], []) standalone_valid_header_two_coupled_empty_models

theorem standalone_valid_header_two_coupled_source_actual_cached_recursion (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    standaloneValidHeaderTwoCoupledSourceQuery key caches =
      match caches.fst.lookup key with
      | some value => (some value, caches)
      | none =>
        let fresh := standaloneValidHeaderTwoCoupledFresh standaloneValidHeaderTwoCoupledSourceQuery key caches
        match fresh.fst with
        | none => (none, fresh.snd)
        | some value => (some value, (standaloneValidHeaderTwoMemoStore key value fresh.snd.fst, fresh.snd.snd)) := by
  change standaloneValidHeaderTwoCoupledFuel (key.snd.snd.length + 1) key caches = _
  rw [standaloneValidHeaderTwoCoupledFuel]
  cases found : caches.fst.lookup key with
  | some value => rfl
  | none =>
    have callback : StandaloneValidHeaderTwoCoupledCallback key.snd.snd.length (standaloneValidHeaderTwoCoupledFuel key.snd.snd.length) := by
      intro child smaller childPositive childOrdered sorted current valid
      exact standalone_valid_header_two_coupled_fuel_models _ child (by omega) childPositive childOrdered sorted current valid
    have same := standalone_valid_header_two_coupled_fresh_congr (standaloneValidHeaderTwoCoupledFuel key.snd.snd.length)
      standaloneValidHeaderTwoCoupledSourceQuery key positive orderedRoots ordered callback (by
        intro entry member proper current valid
        have strict := standalone_valid_header_two_proper_child_strict key.fst key.snd.fst key.snd.snd entry member proper
        have roots := standalone_valid_header_two_child_positive_ordered key.fst key.snd.fst key.snd.snd positive (by omega) entry member
        exact standalone_valid_header_two_coupled_fuel_stable key.snd.snd.length (entry.fst.snd.snd.length + 1) entry.fst
          (by omega) (by omega) roots.1 roots.2
          (standalone_valid_header_two_child_sorted key.fst key.snd.fst key.snd.snd entry member) current valid) caches models
    rw [same]

theorem standalone_valid_header_two_coupled_source_repeat (key : StandaloneValidHeaderTwoKey)
    (positive : 0 < key.fst) (orderedRoots : key.fst ≤ key.snd.fst) (ordered : sortedMassList key.snd.snd = key.snd.snd)
    (caches : StandaloneValidHeaderTwoCoupledCaches) (models : StandaloneValidHeaderTwoCoupledModels caches) :
    standaloneValidHeaderTwoCoupledSourceQuery key (standaloneValidHeaderTwoCoupledSourceQuery key caches).snd =
      standaloneValidHeaderTwoCoupledSourceQuery key caches := by
  have correct := (standalone_valid_header_two_coupled_source_query_models key positive orderedRoots ordered caches models).1
  have present := standalone_valid_header_two_coupled_parent_present (key.snd.snd.length + 1) key caches _ correct
  have hit := standalone_valid_header_two_coupled_cache_hit (key.snd.snd.length + 1) key _ _ present
  change standaloneValidHeaderTwoCoupledFuel (key.snd.snd.length + 1) key
    (standaloneValidHeaderTwoCoupledFuel (key.snd.snd.length + 1) key caches).snd = _
  rw [hit]
  exact Prod.ext correct.symm rfl

end ReducibleFlow.Formal


module
public import StandaloneValidHeaderSomeCoupledCongruence

@[expose] public section

/-! Actual SOME own recursive unbounded scalar memo, executing the
accepted ordinary assembly/block cache queries at each nontrivial miss.
ALL THREE states retained; only successful scalar returns are stored. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSomeCoupledFuel : Nat → StandaloneValidHeaderSomeCoupledQuery
  | 0, weights, caches => (caches.fst.lookup weights, caches)
  | fuel + 1, weights, caches =>
    match caches.fst.lookup weights with
    | some value => (some value, caches)
    | none =>
      let fresh := standaloneValidHeaderSomeCoupledFresh (standaloneValidHeaderSomeCoupledFuel fuel) weights caches
      match fresh.fst with
      | none => (none, fresh.snd)
      | some value => (some value, (standaloneValidHeaderSomeMemoStore weights value fresh.snd.fst, fresh.snd.snd))

theorem standalone_valid_header_some_coupled_fuel_models (fuel : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    (standaloneValidHeaderSomeCoupledFuel fuel weights caches).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledFuel fuel weights caches).snd := by
  induction fuel generalizing weights caches with
  | zero => omega
  | succ fuel ih =>
    cases found : caches.fst.lookup weights with
    | some value =>
      have correct := standalone_valid_header_some_memo_lookup caches.fst models.1 weights value found
      simp only [standaloneValidHeaderSomeCoupledFuel, found]
      exact ⟨congrArg some correct, models⟩
    | none =>
      have callback : StandaloneValidHeaderSomeCoupledCallback weights.length (standaloneValidHeaderSomeCoupledFuel fuel) := by
        intro word smaller positive sorted current valid
        exact ih word (by omega) positive sorted current valid
      have fresh := standalone_valid_header_some_coupled_fresh_models (standaloneValidHeaderSomeCoupledFuel fuel)
        weights nonempty ordered callback caches models
      rw [standaloneValidHeaderSomeCoupledFuel, found]
      dsimp only
      rw [fresh.1]
      exact ⟨rfl, standalone_valid_header_some_memo_store_models _ fresh.2.1 weights _ nonempty ordered rfl, fresh.2.2⟩

theorem standalone_valid_header_some_coupled_cache_hit (fuel : Nat) (weights : List Nat)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (value : Int) (found : caches.fst.lookup weights = some value) :
    standaloneValidHeaderSomeCoupledFuel fuel weights caches = (some value, caches) := by
  cases fuel <;> simp only [standaloneValidHeaderSomeCoupledFuel, found]

theorem standalone_valid_header_some_coupled_parent_present (fuel : Nat) (weights : List Nat)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (value : Int)
    (success : (standaloneValidHeaderSomeCoupledFuel fuel weights caches).fst = some value) :
    (standaloneValidHeaderSomeCoupledFuel fuel weights caches).snd.fst.lookup weights = some value := by
  cases fuel with
  | zero => exact success
  | succ fuel =>
    cases found : caches.fst.lookup weights with
    | some stored => simp only [standaloneValidHeaderSomeCoupledFuel, found] at success ⊢; exact success
    | none =>
      simp only [standaloneValidHeaderSomeCoupledFuel, found] at success ⊢
      cases fresh : (standaloneValidHeaderSomeCoupledFresh (standaloneValidHeaderSomeCoupledFuel fuel) weights caches).fst with
      | none => simp only [fresh] at success; cases success
      | some stored =>
        simp only [fresh] at success ⊢
        exact (standalone_valid_header_some_memo_store_getter _ weights stored).trans success

theorem standalone_valid_header_some_coupled_fuel_stable (fuel other : Nat) (weights : List Nat)
    (enough : weights.length ≤ fuel) (otherEnough : weights.length ≤ other)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    standaloneValidHeaderSomeCoupledFuel fuel weights caches = standaloneValidHeaderSomeCoupledFuel other weights caches := by
  induction fuel generalizing other weights caches with
  | zero => omega
  | succ fuel ih =>
    cases other with
    | zero => omega
    | succ other =>
      cases found : caches.fst.lookup weights with
      | some value => simp only [standaloneValidHeaderSomeCoupledFuel, found]
      | none =>
        have callback : StandaloneValidHeaderSomeCoupledCallback weights.length (standaloneValidHeaderSomeCoupledFuel fuel) := by
          intro child smaller positive sorted current valid
          exact standalone_valid_header_some_coupled_fuel_models fuel child (by omega) positive sorted current valid
        have same := standalone_valid_header_some_coupled_fresh_congr (standaloneValidHeaderSomeCoupledFuel fuel)
          (standaloneValidHeaderSomeCoupledFuel other) weights nonempty ordered callback (by
            intro entry member proper current valid
            have strict := standalone_valid_header_some_proper_child_strict weights entry member proper
            exact ih other entry.fst (by omega) (by omega)
              (standalone_valid_header_some_child_nonempty weights nonempty entry member)
              (standalone_valid_header_some_child_sorted weights entry member) current valid) caches models
        simp only [standaloneValidHeaderSomeCoupledFuel, found, same]

def standaloneValidHeaderSomeCoupledSourceQuery (weights : List Nat) (caches : StandaloneValidHeaderSomeCoupledCaches) :
    Option Int × StandaloneValidHeaderSomeCoupledCaches :=
  standaloneValidHeaderSomeCoupledFuel (weights.length + 1) weights caches

theorem standalone_valid_header_some_coupled_source_query_models (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    (standaloneValidHeaderSomeCoupledSourceQuery weights caches).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledSourceQuery weights caches).snd :=
  standalone_valid_header_some_coupled_fuel_models _ weights (by omega) nonempty ordered caches models

theorem standalone_valid_header_some_coupled_source_cold_count (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights) :
    (standaloneValidHeaderSomeCoupledSourceQuery weights ([], [], [])).fst = some (listHeaderMass weights : Int) ∧
      StandaloneValidHeaderSomeCoupledModels (standaloneValidHeaderSomeCoupledSourceQuery weights ([], [], [])).snd :=
  standalone_valid_header_some_coupled_source_query_models weights nonempty ordered ([], [], []) standalone_valid_header_some_coupled_empty_models

theorem standalone_valid_header_some_coupled_source_actual_cached_recursion (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    standaloneValidHeaderSomeCoupledSourceQuery weights caches =
      match caches.fst.lookup weights with
      | some value => (some value, caches)
      | none =>
        let fresh := standaloneValidHeaderSomeCoupledFresh standaloneValidHeaderSomeCoupledSourceQuery weights caches
        match fresh.fst with
        | none => (none, fresh.snd)
        | some value => (some value, (standaloneValidHeaderSomeMemoStore weights value fresh.snd.fst, fresh.snd.snd)) := by
  change standaloneValidHeaderSomeCoupledFuel (weights.length + 1) weights caches = _
  rw [standaloneValidHeaderSomeCoupledFuel]
  cases found : caches.fst.lookup weights with
  | some value => rfl
  | none =>
    have callback : StandaloneValidHeaderSomeCoupledCallback weights.length (standaloneValidHeaderSomeCoupledFuel weights.length) := by
      intro child smaller positive sorted current valid
      exact standalone_valid_header_some_coupled_fuel_models _ child (by omega) positive sorted current valid
    have same := standalone_valid_header_some_coupled_fresh_congr (standaloneValidHeaderSomeCoupledFuel weights.length)
      standaloneValidHeaderSomeCoupledSourceQuery weights nonempty ordered callback (by
        intro entry member proper current valid
        have strict := standalone_valid_header_some_proper_child_strict weights entry member proper
        exact standalone_valid_header_some_coupled_fuel_stable weights.length (entry.fst.length + 1) entry.fst
          (by omega) (by omega) (standalone_valid_header_some_child_nonempty weights nonempty entry member)
          (standalone_valid_header_some_child_sorted weights entry member) current valid) caches models
    rw [same]

theorem standalone_valid_header_some_coupled_source_repeat (weights : List Nat)
    (nonempty : 0 < weights.length) (ordered : sortedMassList weights = weights)
    (caches : StandaloneValidHeaderSomeCoupledCaches) (models : StandaloneValidHeaderSomeCoupledModels caches) :
    standaloneValidHeaderSomeCoupledSourceQuery weights (standaloneValidHeaderSomeCoupledSourceQuery weights caches).snd =
      standaloneValidHeaderSomeCoupledSourceQuery weights caches := by
  have correct := (standalone_valid_header_some_coupled_source_query_models weights nonempty ordered caches models).1
  have present := standalone_valid_header_some_coupled_parent_present (weights.length + 1) weights caches _ correct
  have hit := standalone_valid_header_some_coupled_cache_hit (weights.length + 1) weights _ _ present
  change standaloneValidHeaderSomeCoupledFuel (weights.length + 1) weights
    (standaloneValidHeaderSomeCoupledFuel (weights.length + 1) weights caches).snd = _
  rw [hit]
  exact Prod.ext correct.symm rfl

theorem standalone_valid_header_some_coupled_fresh_singleton (query : StandaloneValidHeaderSomeCoupledQuery)
    (mass : Nat) (caches : StandaloneValidHeaderSomeCoupledCaches) :
    standaloneValidHeaderSomeCoupledFresh query [mass] caches = (some 1, caches) := rfl

theorem standalone_valid_header_some_coupled_cold_empty_error :
    standaloneValidHeaderSomeCoupledSourceQuery [] ([], [], []) = (none, ([], [], [])) := rfl

end ReducibleFlow.Formal


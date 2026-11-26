module
public import StandaloneValidHeaderStrongRobinsonEvaluator

@[expose] public section

/-! ALL THREE cache key sets are monotone; actual hit, computed parent,
and repeat retain the complete returned state. Unit branches skip BOTH
helper caches exactly. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_strong_robinson_fuel_retains (fuel n : Nat)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    StandaloneValidHeaderStrongRobinsonRetains caches (standaloneValidHeaderStrongRobinsonFuel fuel n caches).snd := by
  induction fuel generalizing n caches with
  | zero => exact standalone_valid_header_strong_robinson_retains_refl caches
  | succ fuel ih =>
    cases found : caches.fst.lookup n with
    | some value =>
      rw [standaloneValidHeaderStrongRobinsonFuel, found]
      exact standalone_valid_header_strong_robinson_retains_refl caches
    | none =>
      rw [standaloneValidHeaderStrongRobinsonFuel, found]
      by_cases small : n ≤ 1
      · rw [ite_eq_left small]
        exact ⟨fun key member => standalone_valid_header_scalar_store_keeps_key caches.fst n key 1 member,
          standalone_valid_header_scalar_retains_refl _, standalone_valid_header_scalar_retains_refl _⟩
      · rw [ite_eq_right small]
        have rooted := standalone_valid_header_itilda_query_retains n caches.snd.fst
        have terms := standalone_valid_header_scalar_terms_preserves
          (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel fuel))
          (fun _ value => value) (List.range' 1 (n - 1)) StandaloneValidHeaderStrongRobinsonRetains
          standalone_valid_header_strong_robinson_retains_refl standalone_valid_header_strong_robinson_retains_trans
          (fun j _ state => standalone_valid_header_strong_robinson_row_retains n j _ (ih j) state)
          (caches.fst, (standaloneValidHeaderItildaQuery n caches.snd.fst).snd, caches.snd.snd)
        have before : StandaloneValidHeaderStrongRobinsonRetains caches
            (caches.fst, (standaloneValidHeaderItildaQuery n caches.snd.fst).snd, caches.snd.snd) :=
          ⟨standalone_valid_header_scalar_retains_refl _, rooted, standalone_valid_header_scalar_retains_refl _⟩
        have total := standalone_valid_header_strong_robinson_retains_trans caches _ _ before terms
        exact ⟨fun key member => standalone_valid_header_scalar_store_keeps_key _ n key _ (total.1 key member), total.2⟩

theorem standalone_valid_header_strong_robinson_query_retains (n : Nat)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    StandaloneValidHeaderStrongRobinsonRetains caches (standaloneValidHeaderStrongRobinsonQuery n caches).snd :=
  standalone_valid_header_strong_robinson_fuel_retains _ n caches

theorem standalone_valid_header_strong_robinson_query_hit (n : Nat)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (value : Int) (found : caches.fst.lookup n = some value) :
    standaloneValidHeaderStrongRobinsonQuery n caches = (value, caches) := by
  rw [standalone_valid_header_strong_robinson_source_equation, found]

theorem standalone_valid_header_strong_robinson_query_parent (n : Nat)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    (standaloneValidHeaderStrongRobinsonQuery n caches).snd.fst.lookup n =
      some (standaloneValidHeaderStrongRobinsonQuery n caches).fst := by
  rw [standalone_valid_header_strong_robinson_source_equation]
  cases found : caches.fst.lookup n with
  | some value => exact found
  | none =>
    by_cases small : n ≤ 1
    · rw [ite_eq_left small]
      exact standalone_valid_header_scalar_store_getter caches.fst n 1
    · rw [ite_eq_right small]
      exact standalone_valid_header_scalar_store_getter _ n _

theorem standalone_valid_header_strong_robinson_query_repeat (n : Nat)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    standaloneValidHeaderStrongRobinsonQuery n (standaloneValidHeaderStrongRobinsonQuery n caches).snd =
      standaloneValidHeaderStrongRobinsonQuery n caches := by
  rw [standalone_valid_header_strong_robinson_query_hit n _ _ (standalone_valid_header_strong_robinson_query_parent n caches)]

theorem standalone_valid_header_strong_robinson_unit_helpers_unchanged (n : Nat) (small : n ≤ 1)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    (standaloneValidHeaderStrongRobinsonQuery n caches).snd.snd = caches.snd := by
  rw [standalone_valid_header_strong_robinson_source_equation]
  cases found : caches.fst.lookup n with
  | some value => rfl
  | none => rw [ite_eq_left small]

theorem standalone_valid_header_strong_robinson_zero_cold :
    standaloneValidHeaderStrongRobinsonQuery 0 ([], [], []) = (1, ([(0, 1)], [], [])) := rfl

theorem standalone_valid_header_strong_robinson_one_cold :
    standaloneValidHeaderStrongRobinsonQuery 1 ([], [], []) = (1, ([(1, 1)], [], [])) := rfl

end ReducibleFlow.Formal


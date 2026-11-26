module
public import StandaloneValidHeaderStrongRobinsonState

@[expose] public section

/-! Actual _strong_labeled: OWN hit, unit base, _itilda BEFORE sum, each
_lam BEFORE smaller Strong, signed residual THEN parent write. Strict
vertex descent derives every callback; full state is fuel-independent. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderStrongRobinsonFuel : Nat → Nat → StandaloneValidHeaderStrongRobinsonCaches →
    Int × StandaloneValidHeaderStrongRobinsonCaches
  | 0, _, caches => (0, caches)
  | fuel + 1, n, caches =>
    match caches.fst.lookup n with
    | some value => (value, caches)
    | none =>
      if n ≤ 1 then (1, (standaloneValidHeaderScalarStore n 1 caches.fst, caches.snd)) else
      let rooted := standaloneValidHeaderItildaQuery n caches.snd.fst
      let terms := standaloneValidHeaderScalarTerms
        (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel fuel))
        (fun _ value => value) (List.range' 1 (n - 1)) (caches.fst, rooted.snd, caches.snd.snd)
      let value := rooted.fst - terms.fst
      (value, (standaloneValidHeaderScalarStore n value terms.snd.fst, terms.snd.snd))

theorem standalone_valid_header_strong_robinson_unit (n : Nat) (small : n ≤ 1) :
    (1 : Int) = standaloneValidHeaderStrongRobinsonValue n := by
  by_cases zero : n = 0
  · subst n; exact robinson_strong_evaluate_model 0
  · have one : n = 1 := by omega
    subst n; exact robinson_strong_evaluate_model 1

theorem standalone_valid_header_strong_robinson_fuel_models (fuel n : Nat) (enough : n < fuel)
    (caches : StandaloneValidHeaderStrongRobinsonCaches) (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonFuel fuel n caches).fst = standaloneValidHeaderStrongRobinsonValue n ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonFuel fuel n caches).snd := by
  induction fuel generalizing n caches with
  | zero => omega
  | succ fuel ih =>
    cases found : caches.fst.lookup n with
    | some value =>
      rw [standaloneValidHeaderStrongRobinsonFuel, found]
      exact ⟨standalone_valid_header_scalar_lookup _ caches.fst models.1 n value found, models⟩
    | none =>
      rw [standaloneValidHeaderStrongRobinsonFuel, found]
      by_cases small : n ≤ 1
      · rw [ite_eq_left small]
        have correct := standalone_valid_header_strong_robinson_unit n small
        exact ⟨correct, standalone_valid_header_scalar_store_models _ _ models.1 n 1 correct, models.2⟩
      · rw [ite_eq_right small]
        have rooted := standalone_valid_header_itilda_query_models n caches.snd.fst models.2.1
        have terms := standalone_valid_header_scalar_terms_models
          (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel fuel))
          (fun _ value => value)
          (fun j => (Binomial (n - 1) (j - 1) : Int) * (GeneralPooledCfgNumber j (n - j) : Int) * (StrongSimpleNumber j : Int))
          StandaloneValidHeaderStrongRobinsonModels (List.range' 1 (n - 1))
          (fun j member state valid => by
            have bounds := List.mem_range'.mp member
            exact standalone_valid_header_strong_robinson_row_models n j (by omega) (by omega) _
              (fun k _ proper current currentModels => ih k (by omega) current currentModels) state valid)
          (caches.fst, (standaloneValidHeaderItildaQuery n caches.snd.fst).snd, caches.snd.snd)
          ⟨models.1, rooted.2, models.2.2⟩
        have correct : (standaloneValidHeaderItildaQuery n caches.snd.fst).fst -
            (standaloneValidHeaderScalarTerms (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel fuel))
              (fun _ value => value) (List.range' 1 (n - 1))
              (caches.fst, (standaloneValidHeaderItildaQuery n caches.snd.fst).snd, caches.snd.snd)).fst =
            standaloneValidHeaderStrongRobinsonValue n := by
          rw [rooted.1, terms.1, standalone_valid_header_strong_robinson_row_sum]
          exact (robinson_strong_number_recurrence n (by omega)).symm
        exact ⟨correct, standalone_valid_header_scalar_store_models _ _ terms.2.1 n _ correct, terms.2.2⟩

theorem standalone_valid_header_strong_robinson_fuel_stable (left right n : Nat)
    (enoughLeft : n < left) (enoughRight : n < right) (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    standaloneValidHeaderStrongRobinsonFuel left n caches = standaloneValidHeaderStrongRobinsonFuel right n caches := by
  induction left generalizing right n caches with
  | zero => omega
  | succ left ih =>
    cases right with
    | zero => omega
    | succ right =>
      cases found : caches.fst.lookup n with
      | some value => simp only [standaloneValidHeaderStrongRobinsonFuel, found]
      | none =>
        simp only [standaloneValidHeaderStrongRobinsonFuel, found]
        by_cases small : n ≤ 1
        · rw [ite_eq_left small, ite_eq_left small]
        · rw [ite_eq_right small, ite_eq_right small]
          have same := standalone_valid_header_scalar_terms_congr
            (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel left))
            (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel right))
            (fun _ value => value) (List.range' 1 (n - 1))
            (fun j member state => by
              have bounds := List.mem_range'.mp member
              exact standalone_valid_header_strong_robinson_row_congr n j _ _
                (fun current => ih right j (by omega) (by omega) current) state)
            (caches.fst, (standaloneValidHeaderItildaQuery n caches.snd.fst).snd, caches.snd.snd)
          rw [same]

def standaloneValidHeaderStrongRobinsonQuery (n : Nat) (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    Int × StandaloneValidHeaderStrongRobinsonCaches := standaloneValidHeaderStrongRobinsonFuel (n + 1) n caches

theorem standalone_valid_header_strong_robinson_source_equation (n : Nat) (caches : StandaloneValidHeaderStrongRobinsonCaches) :
    standaloneValidHeaderStrongRobinsonQuery n caches =
      match caches.fst.lookup n with
      | some value => (value, caches)
      | none => if n ≤ 1 then (1, (standaloneValidHeaderScalarStore n 1 caches.fst, caches.snd)) else
        let rooted := standaloneValidHeaderItildaQuery n caches.snd.fst
        let terms := standaloneValidHeaderScalarTerms (standaloneValidHeaderStrongRobinsonRow n standaloneValidHeaderStrongRobinsonQuery)
          (fun _ value => value) (List.range' 1 (n - 1)) (caches.fst, rooted.snd, caches.snd.snd)
        let value := rooted.fst - terms.fst
        (value, (standaloneValidHeaderScalarStore n value terms.snd.fst, terms.snd.snd)) := by
  rw [standaloneValidHeaderStrongRobinsonQuery, standaloneValidHeaderStrongRobinsonFuel]
  cases found : caches.fst.lookup n with
  | some value => rfl
  | none =>
    by_cases small : n ≤ 1
    · rw [ite_eq_left small, ite_eq_left small]
    · rw [ite_eq_right small, ite_eq_right small]
      dsimp only
      have same := standalone_valid_header_scalar_terms_congr
        (standaloneValidHeaderStrongRobinsonRow n (standaloneValidHeaderStrongRobinsonFuel n))
        (standaloneValidHeaderStrongRobinsonRow n standaloneValidHeaderStrongRobinsonQuery)
        (fun _ value => value) (List.range' 1 (n - 1))
        (fun j member state => by
          have bounds := List.mem_range'.mp member
          exact standalone_valid_header_strong_robinson_row_congr n j _ _ (fun current =>
            standalone_valid_header_strong_robinson_fuel_stable n (j + 1) j (by omega) (Nat.lt_succ_self _) current) state)
        (caches.fst, (standaloneValidHeaderItildaQuery n caches.snd.fst).snd, caches.snd.snd)
      rw [same]

theorem standalone_valid_header_strong_robinson_query_models (n : Nat) (caches : StandaloneValidHeaderStrongRobinsonCaches)
    (models : StandaloneValidHeaderStrongRobinsonModels caches) :
    (standaloneValidHeaderStrongRobinsonQuery n caches).fst = standaloneValidHeaderStrongRobinsonValue n ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonQuery n caches).snd :=
  standalone_valid_header_strong_robinson_fuel_models _ n (Nat.lt_succ_self _) caches models

theorem standalone_valid_header_strong_robinson_cold_native (n : Nat) :
    (standaloneValidHeaderStrongRobinsonQuery n ([], [], [])).fst = robinsonStrongEvaluate n ∧
      StandaloneValidHeaderStrongRobinsonModels (standaloneValidHeaderStrongRobinsonQuery n ([], [], [])).snd := by
  have result := standalone_valid_header_strong_robinson_query_models n ([], [], []) standalone_valid_header_strong_robinson_empty_models
  exact ⟨result.1.trans (robinson_strong_evaluate_model n).symm, result.2⟩

end ReducibleFlow.Formal


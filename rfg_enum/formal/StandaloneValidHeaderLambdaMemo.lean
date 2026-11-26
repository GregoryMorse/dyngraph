module
public import StandaloneValidHeaderItildaMemo

@[expose] public section

/-! ACTUAL _lam(m,n): literal pair key, n==0 base, ordered range(n),
recursive SAME m and strictly smaller n, signed residual/cache write.
All sufficient fuels agree on the entire value and returned memo. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderLambdaMemo := StandaloneValidHeaderScalarMemo (Nat × Nat)
noncomputable def standaloneValidHeaderLambdaValue (key : Nat × Nat) : Int :=
  (GeneralPooledCfgNumber key.fst key.snd : Int)
def StandaloneValidHeaderLambdaModels (memo : StandaloneValidHeaderLambdaMemo) : Prop :=
  StandaloneValidHeaderScalarModels standaloneValidHeaderLambdaValue memo

def standaloneValidHeaderLambdaContribution (n k : Nat) (child : Int) : Int :=
  (Binomial n k : Int) * ((1 : Nat) <<< ((n - k) * (n - 1))) * child

def standaloneValidHeaderLambdaFuel : Nat → Nat → Nat → StandaloneValidHeaderLambdaMemo → Int × StandaloneValidHeaderLambdaMemo
  | 0, _, _, memo => (0, memo)
  | fuel + 1, m, n, memo =>
    match memo.lookup (m, n) with
    | some value => (value, memo)
    | none =>
      if n = 0 then (1, standaloneValidHeaderScalarStore (m, n) 1 memo) else
      let terms := standaloneValidHeaderScalarTerms (standaloneValidHeaderLambdaFuel fuel m)
        (standaloneValidHeaderLambdaContribution n) (List.range n) memo
      let value := ((1 : Nat) <<< (n * (n + m - 1))) - terms.fst
      (value, standaloneValidHeaderScalarStore (m, n) value terms.snd)

theorem standalone_valid_header_lambda_row_sum (m n : Nat) :
    ((List.range n).map (fun k => standaloneValidHeaderLambdaContribution n k (standaloneValidHeaderLambdaValue (m, k)))).sum =
      IntPrefixSum n (fun k => (Binomial n k : Int) *
        ((2 ^ ((n - k) * (n - 1)) : Nat) * (GeneralPooledCfgNumber m k : Int))) := by
  rw [standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  simp only [standaloneValidHeaderLambdaContribution, standaloneValidHeaderLambdaValue, Nat.one_shiftLeft, Int.mul_assoc]

theorem standalone_valid_header_lambda_fuel_models (fuel m n : Nat) (enough : n < fuel)
    (memo : StandaloneValidHeaderLambdaMemo) (models : StandaloneValidHeaderLambdaModels memo) :
    (standaloneValidHeaderLambdaFuel fuel m n memo).fst = standaloneValidHeaderLambdaValue (m, n) ∧
      StandaloneValidHeaderLambdaModels (standaloneValidHeaderLambdaFuel fuel m n memo).snd := by
  induction fuel generalizing n memo with
  | zero => omega
  | succ fuel ih =>
    cases found : memo.lookup (m, n) with
    | some value =>
      rw [standaloneValidHeaderLambdaFuel, found]
      exact ⟨standalone_valid_header_scalar_lookup _ memo models (m, n) value found, models⟩
    | none =>
      rw [standaloneValidHeaderLambdaFuel, found]
      by_cases empty : n = 0
      · subst n
        rw [ite_eq_left rfl]
        have correct : (1 : Int) = standaloneValidHeaderLambdaValue (m, 0) := general_pooled_evaluate_model m 0
        exact ⟨correct, standalone_valid_header_scalar_store_models _ memo models (m, 0) 1 correct⟩
      · rw [ite_eq_right empty]
        have terms := standalone_valid_header_scalar_terms_models (standaloneValidHeaderLambdaFuel fuel m)
          (standaloneValidHeaderLambdaContribution n) (fun k => standaloneValidHeaderLambdaValue (m, k)) StandaloneValidHeaderLambdaModels
          (List.range n) (fun k member state valid => ih k (by have bounds := List.mem_range.mp member; omega) state valid) memo models
        have correct : ((1 : Nat) <<< (n * (n + m - 1))) -
            (standaloneValidHeaderScalarTerms (standaloneValidHeaderLambdaFuel fuel m)
              (standaloneValidHeaderLambdaContribution n) (List.range n) memo).fst = standaloneValidHeaderLambdaValue (m, n) := by
          rw [Nat.one_shiftLeft, terms.1, standalone_valid_header_lambda_row_sum]
          exact (general_pooled_cfg_number_recurrence m n).symm
        exact ⟨correct, standalone_valid_header_scalar_store_models _ _ terms.2 (m, n) _ correct⟩

theorem standalone_valid_header_lambda_fuel_stable (left right m n : Nat)
    (enoughLeft : n < left) (enoughRight : n < right) (memo : StandaloneValidHeaderLambdaMemo) :
    standaloneValidHeaderLambdaFuel left m n memo = standaloneValidHeaderLambdaFuel right m n memo := by
  induction left generalizing right n memo with
  | zero => omega
  | succ left ih =>
    cases right with
    | zero => omega
    | succ right =>
      cases found : memo.lookup (m, n) with
      | some value => simp only [standaloneValidHeaderLambdaFuel, found]
      | none =>
        simp only [standaloneValidHeaderLambdaFuel, found]
        by_cases empty : n = 0
        · rw [ite_eq_left empty, ite_eq_left empty]
        · rw [ite_eq_right empty, ite_eq_right empty]
          have same := standalone_valid_header_scalar_terms_congr (standaloneValidHeaderLambdaFuel left m)
            (standaloneValidHeaderLambdaFuel right m) (standaloneValidHeaderLambdaContribution n)
            (List.range n) (fun k member state => by
              have bounds := List.mem_range.mp member
              exact ih right k (by omega) (by omega) state) memo
          rw [same]

def standaloneValidHeaderLambdaQuery (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo) : Int × StandaloneValidHeaderLambdaMemo :=
  standaloneValidHeaderLambdaFuel (n + 1) m n memo

theorem standalone_valid_header_lambda_source_equation (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo) :
    standaloneValidHeaderLambdaQuery m n memo =
      match memo.lookup (m, n) with
      | some value => (value, memo)
      | none => if n = 0 then (1, standaloneValidHeaderScalarStore (m, n) 1 memo) else
        let terms := standaloneValidHeaderScalarTerms (standaloneValidHeaderLambdaQuery m)
          (standaloneValidHeaderLambdaContribution n) (List.range n) memo
        let value := ((1 : Nat) <<< (n * (n + m - 1))) - terms.fst
        (value, standaloneValidHeaderScalarStore (m, n) value terms.snd) := by
  rw [standaloneValidHeaderLambdaQuery, standaloneValidHeaderLambdaFuel]
  cases found : memo.lookup (m, n) with
  | some value => rfl
  | none =>
    by_cases empty : n = 0
    · rw [ite_eq_left empty, ite_eq_left empty]
    · rw [ite_eq_right empty, ite_eq_right empty]
      have same := standalone_valid_header_scalar_terms_congr (standaloneValidHeaderLambdaFuel n m)
        (standaloneValidHeaderLambdaQuery m) (standaloneValidHeaderLambdaContribution n) (List.range n)
        (fun k member state => by
          have bounds := List.mem_range.mp member
          exact standalone_valid_header_lambda_fuel_stable n (k + 1) m k (by omega) (Nat.lt_succ_self _) state) memo
      rw [same]

theorem standalone_valid_header_lambda_query_models (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo)
    (models : StandaloneValidHeaderLambdaModels memo) :
    (standaloneValidHeaderLambdaQuery m n memo).fst = standaloneValidHeaderLambdaValue (m, n) ∧
      StandaloneValidHeaderLambdaModels (standaloneValidHeaderLambdaQuery m n memo).snd :=
  standalone_valid_header_lambda_fuel_models _ m n (Nat.lt_succ_self _) memo models

theorem standalone_valid_header_lambda_cold_native (m n : Nat) :
    (standaloneValidHeaderLambdaQuery m n []).fst = generalPooledEvaluate m n ∧
      StandaloneValidHeaderLambdaModels (standaloneValidHeaderLambdaQuery m n []).snd := by
  have result := standalone_valid_header_lambda_query_models m n [] (standalone_valid_header_scalar_empty_models _)
  exact ⟨result.1.trans (general_pooled_evaluate_model m n).symm, result.2⟩

theorem standalone_valid_header_lambda_fuel_retains (fuel m n : Nat) (memo : StandaloneValidHeaderLambdaMemo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderLambdaFuel fuel m n memo).snd := by
  induction fuel generalizing n memo with
  | zero => exact standalone_valid_header_scalar_retains_refl memo
  | succ fuel ih =>
    cases found : memo.lookup (m, n) with
    | some value =>
      rw [standaloneValidHeaderLambdaFuel, found]
      exact standalone_valid_header_scalar_retains_refl memo
    | none =>
      rw [standaloneValidHeaderLambdaFuel, found]
      by_cases empty : n = 0
      · rw [ite_eq_left empty]
        exact fun key member => standalone_valid_header_scalar_store_keeps_key memo (m, n) key 1 member
      · rw [ite_eq_right empty]
        have keeps := standalone_valid_header_scalar_terms_preserves (standaloneValidHeaderLambdaFuel fuel m)
          (standaloneValidHeaderLambdaContribution n) (List.range n) StandaloneValidHeaderScalarRetains
          standalone_valid_header_scalar_retains_refl standalone_valid_header_scalar_retains_trans
          (fun k _ state => ih k state) memo
        exact fun key member => standalone_valid_header_scalar_store_keeps_key _ (m, n) key _ (keeps key member)

theorem standalone_valid_header_lambda_query_retains (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderLambdaQuery m n memo).snd :=
  standalone_valid_header_lambda_fuel_retains _ m n memo

theorem standalone_valid_header_lambda_query_hit (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo)
    (value : Int) (found : memo.lookup (m, n) = some value) :
    standaloneValidHeaderLambdaQuery m n memo = (value, memo) := by
  rw [standalone_valid_header_lambda_source_equation, found]

theorem standalone_valid_header_lambda_query_parent (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo) :
    (standaloneValidHeaderLambdaQuery m n memo).snd.lookup (m, n) = some (standaloneValidHeaderLambdaQuery m n memo).fst := by
  rw [standalone_valid_header_lambda_source_equation]
  cases found : memo.lookup (m, n) with
  | some value => exact found
  | none =>
    by_cases empty : n = 0
    · rw [ite_eq_left empty]
      exact standalone_valid_header_scalar_store_getter memo (m, n) 1
    · rw [ite_eq_right empty]
      exact standalone_valid_header_scalar_store_getter _ (m, n) _

theorem standalone_valid_header_lambda_query_repeat (m n : Nat) (memo : StandaloneValidHeaderLambdaMemo) :
    standaloneValidHeaderLambdaQuery m n (standaloneValidHeaderLambdaQuery m n memo).snd = standaloneValidHeaderLambdaQuery m n memo := by
  rw [standalone_valid_header_lambda_query_hit m n _ _ (standalone_valid_header_lambda_query_parent m n memo)]

end ReducibleFlow.Formal


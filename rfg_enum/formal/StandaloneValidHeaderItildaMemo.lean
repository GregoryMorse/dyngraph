module
public import StandaloneValidHeaderScalarTerms

@[expose] public section

/-! ACTUAL _itilda unbounded OWN cache and written range(1,n), including
child-query-before-multiplication and live returned cache. Fuel is only
termination machinery; ALL sufficient fuels produce the same full state. -/
namespace ReducibleFlow.Formal

abbrev StandaloneValidHeaderItildaMemo := StandaloneValidHeaderScalarMemo Nat
noncomputable def standaloneValidHeaderItildaValue (n : Nat) : Int := (GeneralRootedCfgNumber n : Int)
def StandaloneValidHeaderItildaModels (memo : StandaloneValidHeaderItildaMemo) : Prop :=
  StandaloneValidHeaderScalarModels standaloneValidHeaderItildaValue memo

def standaloneValidHeaderItildaContribution (n k : Nat) (child : Int) : Int :=
  (Binomial (n - 1) (k - 1) : Int) * child * ((1 : Nat) <<< ((n - k) * (n - 1)))

def standaloneValidHeaderItildaFuel : Nat → Nat → StandaloneValidHeaderItildaMemo → Int × StandaloneValidHeaderItildaMemo
  | 0, _, memo => (0, memo)
  | fuel + 1, n, memo =>
    match memo.lookup n with
    | some value => (value, memo)
    | none =>
      if n = 0 then (1, standaloneValidHeaderScalarStore n 1 memo) else
      let terms := standaloneValidHeaderScalarTerms (standaloneValidHeaderItildaFuel fuel)
        (standaloneValidHeaderItildaContribution n) (List.range' 1 (n - 1)) memo
      let value := ((1 : Nat) <<< (n * (n - 1))) - terms.fst
      (value, standaloneValidHeaderScalarStore n value terms.snd)

theorem standalone_valid_header_itilda_row_sum (n : Nat) :
    ((List.range' 1 (n - 1)).map (fun k => standaloneValidHeaderItildaContribution n k (standaloneValidHeaderItildaValue k))).sum =
      IntPrefixSum (n - 1) (fun m => (Binomial (n - 1) m : Int) *
        ((GeneralRootedCfgNumber (m + 1) : Int) * (2 ^ ((n - (m + 1)) * (n - 1)) : Nat))) := by
  rw [List.range'_eq_map_range, List.map_map, standalone_cfg_prefix_as_range]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_def, standaloneValidHeaderItildaContribution, standaloneValidHeaderItildaValue,
    Nat.add_comm 1, Nat.add_sub_cancel, Nat.one_shiftLeft, Int.mul_assoc]

theorem standalone_valid_header_itilda_fuel_models (fuel n : Nat) (enough : n < fuel)
    (memo : StandaloneValidHeaderItildaMemo) (models : StandaloneValidHeaderItildaModels memo) :
    (standaloneValidHeaderItildaFuel fuel n memo).fst = standaloneValidHeaderItildaValue n ∧
      StandaloneValidHeaderItildaModels (standaloneValidHeaderItildaFuel fuel n memo).snd := by
  induction fuel generalizing n memo with
  | zero => omega
  | succ fuel ih =>
    cases found : memo.lookup n with
    | some value =>
      rw [standaloneValidHeaderItildaFuel, found]
      exact ⟨standalone_valid_header_scalar_lookup _ memo models n value found, models⟩
    | none =>
      rw [standaloneValidHeaderItildaFuel, found]
      by_cases empty : n = 0
      · subst n
        rw [ite_eq_left rfl]
        have correct : (1 : Int) = standaloneValidHeaderItildaValue 0 := general_rooted_evaluate_model 0
        exact ⟨correct, standalone_valid_header_scalar_store_models _ memo models 0 1 correct⟩
      · rw [ite_eq_right empty]
        have terms := standalone_valid_header_scalar_terms_models (standaloneValidHeaderItildaFuel fuel)
          (standaloneValidHeaderItildaContribution n) standaloneValidHeaderItildaValue StandaloneValidHeaderItildaModels
          (List.range' 1 (n - 1)) (fun k member state valid => by
            have bounds := List.mem_range'.mp member
            exact ih k (by omega) state valid) memo models
        have correct : ((1 : Nat) <<< (n * (n - 1))) -
            (standaloneValidHeaderScalarTerms (standaloneValidHeaderItildaFuel fuel)
              (standaloneValidHeaderItildaContribution n) (List.range' 1 (n - 1)) memo).fst = standaloneValidHeaderItildaValue n := by
          rw [Nat.one_shiftLeft, terms.1, standalone_valid_header_itilda_row_sum]
          exact (general_rooted_cfg_number_recurrence n (by omega)).symm
        exact ⟨correct, standalone_valid_header_scalar_store_models _ _ terms.2 n _ correct⟩

theorem standalone_valid_header_itilda_fuel_stable (left right n : Nat)
    (enoughLeft : n < left) (enoughRight : n < right) (memo : StandaloneValidHeaderItildaMemo) :
    standaloneValidHeaderItildaFuel left n memo = standaloneValidHeaderItildaFuel right n memo := by
  induction left generalizing right n memo with
  | zero => omega
  | succ left ih =>
    cases right with
    | zero => omega
    | succ right =>
      cases found : memo.lookup n with
      | some value => simp only [standaloneValidHeaderItildaFuel, found]
      | none =>
        simp only [standaloneValidHeaderItildaFuel, found]
        by_cases empty : n = 0
        · rw [ite_eq_left empty, ite_eq_left empty]
        · rw [ite_eq_right empty, ite_eq_right empty]
          have same := standalone_valid_header_scalar_terms_congr (standaloneValidHeaderItildaFuel left)
            (standaloneValidHeaderItildaFuel right) (standaloneValidHeaderItildaContribution n)
            (List.range' 1 (n - 1)) (fun k member state => by
              have bounds := List.mem_range'.mp member
              exact ih right k (by omega) (by omega) state) memo
          rw [same]

def standaloneValidHeaderItildaQuery (n : Nat) (memo : StandaloneValidHeaderItildaMemo) : Int × StandaloneValidHeaderItildaMemo :=
  standaloneValidHeaderItildaFuel (n + 1) n memo

theorem standalone_valid_header_itilda_source_equation (n : Nat) (memo : StandaloneValidHeaderItildaMemo) :
    standaloneValidHeaderItildaQuery n memo =
      match memo.lookup n with
      | some value => (value, memo)
      | none => if n = 0 then (1, standaloneValidHeaderScalarStore n 1 memo) else
        let terms := standaloneValidHeaderScalarTerms standaloneValidHeaderItildaQuery
          (standaloneValidHeaderItildaContribution n) (List.range' 1 (n - 1)) memo
        let value := ((1 : Nat) <<< (n * (n - 1))) - terms.fst
        (value, standaloneValidHeaderScalarStore n value terms.snd) := by
  rw [standaloneValidHeaderItildaQuery, standaloneValidHeaderItildaFuel]
  cases found : memo.lookup n with
  | some value => rfl
  | none =>
    by_cases empty : n = 0
    · rw [ite_eq_left empty, ite_eq_left empty]
    · rw [ite_eq_right empty, ite_eq_right empty]
      have same := standalone_valid_header_scalar_terms_congr (standaloneValidHeaderItildaFuel n)
        standaloneValidHeaderItildaQuery (standaloneValidHeaderItildaContribution n) (List.range' 1 (n - 1))
        (fun k member state => by
          have bounds := List.mem_range'.mp member
          exact standalone_valid_header_itilda_fuel_stable n (k + 1) k (by omega) (Nat.lt_succ_self _) state) memo
      rw [same]

theorem standalone_valid_header_itilda_query_models (n : Nat) (memo : StandaloneValidHeaderItildaMemo)
    (models : StandaloneValidHeaderItildaModels memo) :
    (standaloneValidHeaderItildaQuery n memo).fst = standaloneValidHeaderItildaValue n ∧
      StandaloneValidHeaderItildaModels (standaloneValidHeaderItildaQuery n memo).snd :=
  standalone_valid_header_itilda_fuel_models _ n (Nat.lt_succ_self _) memo models

theorem standalone_valid_header_itilda_cold_native (n : Nat) :
    (standaloneValidHeaderItildaQuery n []).fst = generalRootedEvaluate n ∧
      StandaloneValidHeaderItildaModels (standaloneValidHeaderItildaQuery n []).snd := by
  have result := standalone_valid_header_itilda_query_models n [] (standalone_valid_header_scalar_empty_models _)
  exact ⟨result.1.trans (general_rooted_evaluate_model n).symm, result.2⟩

theorem standalone_valid_header_itilda_fuel_retains (fuel n : Nat) (memo : StandaloneValidHeaderItildaMemo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderItildaFuel fuel n memo).snd := by
  induction fuel generalizing n memo with
  | zero => exact standalone_valid_header_scalar_retains_refl memo
  | succ fuel ih =>
    cases found : memo.lookup n with
    | some value =>
      rw [standaloneValidHeaderItildaFuel, found]
      exact standalone_valid_header_scalar_retains_refl memo
    | none =>
      rw [standaloneValidHeaderItildaFuel, found]
      by_cases empty : n = 0
      · rw [ite_eq_left empty]
        exact fun key member => standalone_valid_header_scalar_store_keeps_key memo n key 1 member
      · rw [ite_eq_right empty]
        have keeps := standalone_valid_header_scalar_terms_preserves (standaloneValidHeaderItildaFuel fuel)
          (standaloneValidHeaderItildaContribution n) (List.range' 1 (n - 1)) StandaloneValidHeaderScalarRetains
          standalone_valid_header_scalar_retains_refl standalone_valid_header_scalar_retains_trans
          (fun k _ state => ih k state) memo
        exact fun key member => standalone_valid_header_scalar_store_keeps_key _ n key _ (keeps key member)

theorem standalone_valid_header_itilda_query_retains (n : Nat) (memo : StandaloneValidHeaderItildaMemo) :
    StandaloneValidHeaderScalarRetains memo (standaloneValidHeaderItildaQuery n memo).snd :=
  standalone_valid_header_itilda_fuel_retains _ n memo

theorem standalone_valid_header_itilda_query_hit (n : Nat) (memo : StandaloneValidHeaderItildaMemo)
    (value : Int) (found : memo.lookup n = some value) :
    standaloneValidHeaderItildaQuery n memo = (value, memo) := by
  rw [standalone_valid_header_itilda_source_equation, found]

theorem standalone_valid_header_itilda_query_parent (n : Nat) (memo : StandaloneValidHeaderItildaMemo) :
    (standaloneValidHeaderItildaQuery n memo).snd.lookup n = some (standaloneValidHeaderItildaQuery n memo).fst := by
  rw [standalone_valid_header_itilda_source_equation]
  cases found : memo.lookup n with
  | some value => exact found
  | none =>
    by_cases empty : n = 0
    · rw [ite_eq_left empty]
      exact standalone_valid_header_scalar_store_getter memo n 1
    · rw [ite_eq_right empty]
      exact standalone_valid_header_scalar_store_getter _ n _

theorem standalone_valid_header_itilda_query_repeat (n : Nat) (memo : StandaloneValidHeaderItildaMemo) :
    standaloneValidHeaderItildaQuery n (standaloneValidHeaderItildaQuery n memo).snd = standaloneValidHeaderItildaQuery n memo := by
  rw [standalone_valid_header_itilda_query_hit n _ _ (standalone_valid_header_itilda_query_parent n memo)]

end ReducibleFlow.Formal


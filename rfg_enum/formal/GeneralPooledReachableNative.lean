module
public import GeneralPooledReachableSizeFormula
public import ExponentialSubstitutionIdentities

@[expose] public section

/-! Robinson's literal _lam recurrence and a terminating evaluator.
The signed residual is proved equal to the full natural graph cardinality
before any natural extraction. Every recursive query decreases vertex count. -/
namespace ReducibleFlow.Formal

theorem general_pooled_cfg_number_recurrence (m n : Nat) :
    (GeneralPooledCfgNumber m n : Int) = (2 ^ (n * (n + m - 1)) : Nat) -
      IntPrefixSum n (fun k => (Binomial n k : Int) *
        ((2 ^ ((n - k) * (n - 1)) : Nat) * (GeneralPooledCfgNumber m k : Int))) := by
  have counted := general_pooled_reachable_whole_size_sum (finListing m) (finListing n)
  rw [fin_listing_length, fin_listing_length, int_prefix_sum_succ,
    binomial_diagonal, Nat.sub_self, Nat.zero_mul, Nat.pow_zero,
    Int.natCast_one, Int.one_mul, Int.mul_one] at counted
  have order : IntPrefixSum n (fun k => (Binomial n k : Int) *
      ((GeneralPooledCfgNumber m k : Int) * (2 ^ ((n - k) * (n - 1)) : Nat))) =
      IntPrefixSum n (fun k => (Binomial n k : Int) *
        ((2 ^ ((n - k) * (n - 1)) : Nat) * (GeneralPooledCfgNumber m k : Int))) := by
    apply int_prefix_sum_congr
    intro k _
    rw [Int.mul_comm (GeneralPooledCfgNumber m k : Int)]
  rw [order] at counted
  omega

def generalPooledEvaluateFuel : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | _ + 1, _, 0 => 1
  | fuel + 1, m, n + 1 => (2 ^ ((n + 1) * (n + 1 + m - 1)) : Nat) -
      IntPrefixSum (n + 1) (fun k => (Binomial (n + 1) k : Int) *
        ((2 ^ ((n + 1 - k) * n) : Nat) * generalPooledEvaluateFuel fuel m k))

theorem general_pooled_evaluate_fuel_model (fuel m n : Nat) (enough : n < fuel) :
    generalPooledEvaluateFuel fuel m n = (GeneralPooledCfgNumber m n : Int) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      rw [generalPooledEvaluateFuel, general_pooled_cfg_empty_vertices]
      rfl
    | succ n =>
      change (2 ^ ((n + 1) * (n + 1 + m - 1)) : Nat) -
        IntPrefixSum (n + 1) (fun k => (Binomial (n + 1) k : Int) *
          ((2 ^ ((n + 1 - k) * n) : Nat) * generalPooledEvaluateFuel fuel m k)) = _
      rw [general_pooled_cfg_number_recurrence m (n + 1)]
      apply congrArg (fun residual : Int => (2 ^ ((n + 1) * (n + 1 + m - 1)) : Nat) - residual)
      apply int_prefix_sum_congr
      intro k proper
      rw [ih k (by omega), show n + 1 - 1 = n by omega]

def generalPooledEvaluate (m n : Nat) : Int := generalPooledEvaluateFuel (n + 1) m n

theorem general_pooled_evaluate_model (m n : Nat) :
    generalPooledEvaluate m n = (GeneralPooledCfgNumber m n : Int) :=
  general_pooled_evaluate_fuel_model _ m n (Nat.lt_succ_self _)

def generalPooledNative (m n : Nat) : Nat := (generalPooledEvaluate m n).toNat

theorem general_pooled_native_export (m n : Nat) : generalPooledNative m n = GeneralPooledCfgNumber m n := by
  rw [generalPooledNative, general_pooled_evaluate_model, Int.toNat_natCast]

theorem general_pooled_native_arbitrary_frame {P : Type} {V : Type}
    (pools : FiniteListing P) (vertices : FiniteListing V) :
    generalPooledNative pools.elements.length vertices.elements.length =
      finiteCardinality ⟨generalPooledCfgListing pools vertices⟩ :=
  (general_pooled_native_export _ _).trans (general_pooled_cfg_count_by_size pools vertices).symm

theorem general_pooled_native_empty_vertices (m : Nat) : generalPooledNative m 0 = 1 := by
  rw [general_pooled_native_export, general_pooled_cfg_empty_vertices]

theorem general_pooled_native_empty_pool (n : Nat) (positive : 0 < n) : generalPooledNative 0 n = 0 := by
  rw [general_pooled_native_export, general_pooled_cfg_empty_pool n positive]

end ReducibleFlow.Formal


module
public import GeneralRootReachableSizeFormula
public import ExponentialSubstitutionIdentities

@[expose] public section

/-! The actual all-order _itilda recurrence, derived from the entire
digraph decomposition, and its terminating signed native evaluator. -/
namespace ReducibleFlow.Formal

theorem general_rooted_cfg_number_recurrence (n : Nat) (positive : 0 < n) :
    (GeneralRootedCfgNumber n : Int) = (2 ^ (n * (n - 1)) : Nat) -
      IntPrefixSum (n - 1) (fun m => (Binomial (n - 1) m : Int) *
        ((GeneralRootedCfgNumber (m + 1) : Int) * (2 ^ ((n - (m + 1)) * (n - 1)) : Nat))) := by
  cases n with
  | zero => omega
  | succ n =>
    have counted := general_root_reachable_whole_size_sum (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
    rw [fin_listing_length, show n + 1 - 1 = n by omega, int_prefix_sum_succ,
      binomial_diagonal, Nat.sub_self, Nat.zero_mul, Nat.pow_zero, Int.natCast_one,
      Int.one_mul, Int.mul_one] at counted
    change (GeneralRootedCfgNumber (n + 1) : Int) = (2 ^ ((n + 1) * n) : Nat) -
      IntPrefixSum n (fun m => (Binomial n m : Int) *
        ((GeneralRootedCfgNumber (m + 1) : Int) * (2 ^ ((n + 1 - (m + 1)) * n) : Nat)))
    omega

def generalRootedEvaluateFuel : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 1
  | fuel + 1, n + 1 => (2 ^ ((n + 1) * n) : Nat) -
      IntPrefixSum n (fun m => (Binomial n m : Int) *
        (generalRootedEvaluateFuel fuel (m + 1) * (2 ^ ((n + 1 - (m + 1)) * n) : Nat)))

theorem general_rooted_evaluate_fuel_model (fuel n : Nat) (enough : n < fuel) :
    generalRootedEvaluateFuel fuel n = (GeneralRootedCfgNumber n : Int) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change (2 ^ ((n + 1) * n) : Nat) -
        IntPrefixSum n (fun m => (Binomial n m : Int) *
          (generalRootedEvaluateFuel fuel (m + 1) * (2 ^ ((n + 1 - (m + 1)) * n) : Nat))) = _
      rw [general_rooted_cfg_number_recurrence (n + 1) (Nat.zero_lt_succ n)]
      apply congrArg (fun residual : Int => (2 ^ ((n + 1) * n) : Nat) - residual)
      apply int_prefix_sum_congr
      intro m proper
      rw [ih (m + 1) (by omega), show n + 1 - 1 = n by omega]

def generalRootedEvaluate (n : Nat) : Int := generalRootedEvaluateFuel (n + 1) n

theorem general_rooted_evaluate_model (n : Nat) : generalRootedEvaluate n = (GeneralRootedCfgNumber n : Int) :=
  general_rooted_evaluate_fuel_model _ n (Nat.lt_succ_self n)

def A396110Native (n : Nat) : Nat := (generalRootedEvaluate n).toNat

noncomputable abbrev A396110EntryNumber := GeneralRootedCfgNumber

theorem a396110_native_export (n : Nat) : A396110Native n = A396110EntryNumber n := by
  rw [A396110Native, general_rooted_evaluate_model, Int.toNat_natCast]

theorem a396110_native_arbitrary_frame {V : Type} (vertices : FiniteListing V) (h : V) :
    A396110Native vertices.elements.length = finiteCardinality ⟨generalRootedCfgListing vertices h⟩ :=
  (a396110_native_export _).trans (general_rooted_cfg_count_by_size vertices h).symm

end ReducibleFlow.Formal


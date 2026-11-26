module
public import RobinsonStrongSccCounts

@[expose] public section

/-! The actual total-strong Robinson helper, with proved _itilda and
lambda callbacks and strict vertex-count descent. Its output is the
manuscript's full StrongSimpleNumber, not an assumed total count. -/
namespace ReducibleFlow.Formal

theorem robinson_strong_number_recurrence (n : Nat) (positive : 0 < n) :
    (StrongSimpleNumber n : Int) = (GeneralRootedCfgNumber n : Int) -
      IntPrefixSum (n - 1) (fun m => (Binomial (n - 1) m : Int) *
        ((GeneralPooledCfgNumber (m + 1) (n - (m + 1)) : Int) * (StrongSimpleNumber (m + 1) : Int))) := by
  cases n with
  | zero => omega
  | succ n =>
    have counted := robinson_root_scc_whole_size_sum (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩
    rw [fin_listing_length, show n + 1 - 1 = n by omega, int_prefix_sum_succ,
      binomial_diagonal, Nat.sub_self, general_pooled_cfg_empty_vertices,
      Int.natCast_one, Int.one_mul] at counted
    change (StrongSimpleNumber (n + 1) : Int) = (GeneralRootedCfgNumber (n + 1) : Int) -
      IntPrefixSum n (fun m => (Binomial n m : Int) *
        ((GeneralPooledCfgNumber (m + 1) (n + 1 - (m + 1)) : Int) * (StrongSimpleNumber (m + 1) : Int)))
    omega

def robinsonStrongEvaluateFuel : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 1
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 => generalRootedEvaluate (n + 2) -
      IntPrefixSum (n + 1) (fun m => (Binomial (n + 1) m : Int) *
        (generalPooledEvaluate (m + 1) (n + 2 - (m + 1)) * robinsonStrongEvaluateFuel fuel (m + 1)))

theorem robinson_strong_evaluate_fuel_model (fuel n : Nat) (enough : n < fuel) :
    robinsonStrongEvaluateFuel fuel n = (StrongSimpleNumber n : Int) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      rw [robinsonStrongEvaluateFuel, robinson_strong_empty]
      rfl
    | succ n =>
      cases n with
      | zero =>
        rw [robinsonStrongEvaluateFuel, robinson_strong_singleton]
        rfl
      | succ n =>
        change generalRootedEvaluate (n + 2) - IntPrefixSum (n + 1) (fun m => (Binomial (n + 1) m : Int) *
          (generalPooledEvaluate (m + 1) (n + 2 - (m + 1)) * robinsonStrongEvaluateFuel fuel (m + 1))) = _
        rw [general_rooted_evaluate_model, robinson_strong_number_recurrence (n + 2) (by omega)]
        apply congrArg (fun residual : Int => (GeneralRootedCfgNumber (n + 2) : Int) - residual)
        apply int_prefix_sum_congr
        intro m proper
        rw [ih (m + 1) (by omega), general_pooled_evaluate_model, show n + 2 - 1 = n + 1 by omega]

def robinsonStrongEvaluate (n : Nat) : Int := robinsonStrongEvaluateFuel (n + 1) n

theorem robinson_strong_evaluate_model (n : Nat) : robinsonStrongEvaluate n = (StrongSimpleNumber n : Int) :=
  robinson_strong_evaluate_fuel_model _ n (Nat.lt_succ_self _)

def A003030Native (n : Nat) : Nat := (robinsonStrongEvaluate n).toNat

theorem a003030_native_export (n : Nat) : A003030Native n = StrongSimpleNumber n := by
  rw [A003030Native, robinson_strong_evaluate_model, Int.toNat_natCast]

theorem a003030_native_arbitrary_frame {V : Type} (vertices : FiniteListing V) :
    A003030Native vertices.elements.length = finiteCardinality ⟨strongSimpleGraphListing vertices⟩ :=
  (a003030_native_export _).trans (robinson_strong_graph_count_by_size vertices).symm

end ReducibleFlow.Formal


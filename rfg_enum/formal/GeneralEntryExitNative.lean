module
public import GeneralEntryExitSizeFormula

@[expose] public section

/-! The exact _sssink recurrence derived from the whole cardinality sum,
with proved _itilda/_lam callbacks and strict-size recursion. -/
namespace ReducibleFlow.Formal

theorem general_entry_exit_cfg_number_recurrence (n : Nat) (enough : 2 ≤ n) :
    (GeneralEntryExitCfgNumber n : Int) = (GeneralRootedCfgNumber n : Int) -
      IntPrefixSum (n - 2) (fun m => (Binomial (n - 2) m : Int) *
        ((GeneralEntryExitCfgNumber (m + 2) : Int) *
          (GeneralPooledCfgNumber (m + 2) (n - (m + 2)) : Int))) := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      let entry : Fin (n + 2) := ⟨0, Nat.zero_lt_succ (n + 1)⟩
      let exit := Fin.last (n + 1)
      have different : entry ≠ exit := by
        intro same
        have values := congrArg Fin.val same
        change 0 = n + 1 at values
        omega
      have counted := general_entry_exit_whole_size_sum (finListing (n + 2)) entry exit different
      rw [fin_listing_length, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
        int_prefix_sum_succ, binomial_diagonal, Nat.sub_self, general_pooled_cfg_empty_vertices,
        Int.natCast_one, Int.one_mul, Int.mul_one] at counted
      change (GeneralEntryExitCfgNumber (n + 2) : Int) = (GeneralRootedCfgNumber (n + 2) : Int) -
        IntPrefixSum n (fun m => (Binomial n m : Int) *
          ((GeneralEntryExitCfgNumber (m + 2) : Int) *
            (GeneralPooledCfgNumber (m + 2) (n + 2 - (m + 2)) : Int)))
      omega

def generalEntryExitEvaluateFuel : Nat → Nat → Int
  | 0, _ => 0
  | _ + 1, 0 => 1
  | _ + 1, 1 => 1
  | fuel + 1, n + 2 => generalRootedEvaluate (n + 2) -
      IntPrefixSum n (fun m => (Binomial n m : Int) *
        (generalEntryExitEvaluateFuel fuel (m + 2) * generalPooledEvaluate (m + 2) (n + 2 - (m + 2))))

theorem general_entry_exit_evaluate_fuel_model (fuel n : Nat) (enough : n < fuel) :
    generalEntryExitEvaluateFuel fuel n = (GeneralEntryExitCfgNumber n : Int) := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero =>
        rw [generalEntryExitEvaluateFuel, general_entry_exit_cfg_singleton]
        rfl
      | succ n =>
        change generalRootedEvaluate (n + 2) - IntPrefixSum n (fun m => (Binomial n m : Int) *
          (generalEntryExitEvaluateFuel fuel (m + 2) * generalPooledEvaluate (m + 2) (n + 2 - (m + 2)))) = _
        rw [general_rooted_evaluate_model, general_entry_exit_cfg_number_recurrence (n + 2) (by omega)]
        apply congrArg (fun residual : Int => (GeneralRootedCfgNumber (n + 2) : Int) - residual)
        apply int_prefix_sum_congr
        intro m proper
        rw [ih (m + 2) (by omega), general_pooled_evaluate_model, show n + 2 - 2 = n by omega]

def generalEntryExitEvaluate (n : Nat) : Int := generalEntryExitEvaluateFuel (n + 1) n

theorem general_entry_exit_evaluate_model (n : Nat) :
    generalEntryExitEvaluate n = (GeneralEntryExitCfgNumber n : Int) :=
  general_entry_exit_evaluate_fuel_model _ n (Nat.lt_succ_self _)

def A396136Native (n : Nat) : Nat := (generalEntryExitEvaluate n).toNat

noncomputable abbrev A396136EntryNumber := GeneralEntryExitCfgNumber

theorem a396136_native_export (n : Nat) : A396136Native n = A396136EntryNumber n := by
  rw [A396136Native, general_entry_exit_evaluate_model, Int.toNat_natCast]

theorem a396136_native_arbitrary_frame {V : Type} (vertices : FiniteListing V) (h t : V) (different : h ≠ t) :
    A396136Native vertices.elements.length = finiteCardinality ⟨generalEntryExitCfgListing vertices h t⟩ :=
  (a396136_native_export _).trans (general_entry_exit_cfg_count_by_size vertices h t different).symm

end ReducibleFlow.Formal


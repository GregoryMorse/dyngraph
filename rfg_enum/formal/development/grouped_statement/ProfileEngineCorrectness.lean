module
public import ProfileEngine

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Every effective table read decreases the mass/stage rank strictly. -/
theorem cycle_transition_smaller (first second : CycleAddress → Int) (address : CycleAddress)
    (agree : ∀ child, cycleRank child<cycleRank address → first child=second child) :
    cycleTransition first address=cycleTransition second address := by
  cases address with
  | block p o =>
      apply congrArg (fun n : Nat => (n : Int))
      apply block_profile_transition_cell_smaller_lookup
      · intro child smaller
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
  | acyclic p o =>
      apply congrArg (fun n : Nat => (n : Int))
      apply acyclic_profile_transition_cell_smaller_lookup
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
  | marked p q o =>
      apply marked_acyclic_profile_transition_cell_bounded_lookup
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
  | reachable a p o =>
      apply congrArg (fun n : Nat => (n : Int))
      apply reachable_profile_transition_cell_smaller_lookup
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
      · intro child smaller output
        apply congrArg Int.toNat
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
  | markedReachable p q o =>
      apply marked_reachable_profile_transition_cell_smaller_lookup p q o
        (fun p q r => first (.marked p q r)) (fun p q r => second (.marked p q r))
        (fun p q r => first (.markedReachable p q r)) (fun p q r => second (.markedReachable p q r))
      · intro firstChild secondChild smaller output
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
      · intro firstChild secondChild smaller output
        apply agree
        simp only [cycleRank,cycle_mass_eq]
        omega
  | header p =>
      apply congrArg (fun n : Nat => (n : Int))
      apply fixed_header_profile_transition_cell_bounded_lookup
      intro firstChild secondChild smaller output
      apply agree
      simp only [cycleRank,cycle_mass_eq]
      omega

/-- All entries stabilize to their graph-defined values once fuel exceeds rank. -/
theorem cycle_run_exact (fuel : Nat) (address : CycleAddress) (enough : cycleRank address<fuel) :
    cycleRun fuel address=cycleInterpretation address := by
  induction fuel generalizing address with
  | zero => omega
  | succ fuel ih =>
      rw [cycleRun]
      calc
        cycleTransition (cycleRun fuel) address=cycleTransition cycleInterpretation address :=
          cycle_transition_smaller _ _ address (fun child smaller => ih child (by omega))
        _ = _ := cycle_interpretation_fixed address

/-- The finite recurrence has exactly one all-order solution. -/
theorem cycle_solution_unique (values : CycleAddress → Int)
    (fixed : ∀ address, cycleTransition values address=values address) :
    values=cycleInterpretation := by
  funext address
  have general : ∀ n address, cycleRank address=n → values address=cycleInterpretation address := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro address rank
      calc
        values address=cycleTransition values address := (fixed address).symm
        _ = cycleTransition cycleInterpretation address :=
          cycle_transition_smaller _ _ address (fun child smaller =>
            ih (cycleRank child) (by omega) child rfl)
        _ = _ := cycle_interpretation_fixed address
  exact general (cycleRank address) address rfl

/-- The exact graph-defined fixed-header count is generated without reading it. -/
theorem cycle_header_compiled (p : NumericCycleProfile) :
    cycleRun (cycleRank (.header p)+1) (.header p)=(cycleFixedStrong p : Int) := by
  rw [cycle_run_exact _ _ (by omega)]
  exact congrArg (fun n : Nat => (n : Int)) (cycle_fixed_strong_eq p).symm

#print axioms cycle_transition_smaller
#print axioms cycle_run_exact
#print axioms cycle_solution_unique
#print axioms cycle_header_compiled
end ReducibleFlow.Statement

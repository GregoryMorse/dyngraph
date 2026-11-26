module
public import RecurrencePortLinks

/-! Independent total fixed-point meanings for the Gamma producer and the
paired SCC programs. The equations contain the complete arithmetic steps;
their uniqueness uses only the explicit strictly smaller recursive reads. -/
@[expose] public section
namespace ReducibleFlow.Statement

abbrev SCCProgramValue :=
  ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock) ×
  ((Nat → List Nat → Int) → (List Nat → Int) → ElectionStock)

def electionSCCPrograms : SCCProgramValue :=
  ⟨electionSourceFunctional, electionAssemblyFunctional⟩

def SCCProgramEquations (candidate : SCCProgramValue) : Prop :=
  (∀ ordinary valid word observe, candidate.1 ordinary valid word observe =
    electionSourceStep ordinary valid (fun child observation =>
      if smaller : child.sum < word.sum then candidate.1 ordinary valid child observation else 0) word observe) ∧
  (∀ ordinary valid word observe, candidate.2 ordinary valid word observe =
    electionAssemblyStep (candidate.1 ordinary valid) (fun child observation =>
      if smaller : child.sum < word.sum then candidate.2 ordinary valid child observation else 0) word observe)

theorem scc_program_equations_native : SCCProgramEquations electionSCCPrograms := by
  constructor
  · intro ordinary valid word observe
    change electionSourceFunctional ordinary valid word observe = _
    conv_lhs => rw [electionSourceFunctional]
    rfl
  · intro ordinary valid word observe
    change electionAssemblyFunctional ordinary valid word observe = _
    conv_lhs => rw [electionAssemblyFunctional]
    rfl

theorem scc_program_equations_unique (candidate : SCCProgramValue)
    (specified : SCCProgramEquations candidate) : candidate = electionSCCPrograms := by
  have source : candidate.1 = electionSCCPrograms.1 := by
    funext ordinary valid word observe
    have all : ∀ size word, word.sum = size → ∀ observe,
        candidate.1 ordinary valid word observe = electionSCCPrograms.1 ordinary valid word observe := by
      intro size
      induction size using Nat.strong_induction_on with
      | h size earlier =>
        intro word total observe
        rw [specified.1 ordinary valid word observe,
          scc_program_equations_native.1 ordinary valid word observe]
        apply congrArg (fun children => electionSourceStep ordinary valid children word observe)
        funext child observation
        by_cases smaller : child.sum < word.sum
        · simp only [dite_eq_left smaller]
          exact earlier child.sum (by simpa only [← total] using smaller) child rfl observation
        · simp only [dite_eq_right smaller]
    exact all word.sum word rfl observe
  have assembly : candidate.2 = electionSCCPrograms.2 := by
    funext ordinary valid word observe
    have all : ∀ size word, word.sum = size → ∀ observe,
        candidate.2 ordinary valid word observe = electionSCCPrograms.2 ordinary valid word observe := by
      intro size
      induction size using Nat.strong_induction_on with
      | h size earlier =>
        intro word total observe
        rw [specified.2 ordinary valid word observe,
          scc_program_equations_native.2 ordinary valid word observe, source]
        apply congrArg (fun children => electionAssemblyStep
          (electionSCCPrograms.1 ordinary valid) children word observe)
        funext child observation
        by_cases smaller : child.sum < word.sum
        · simp only [dite_eq_left smaller]
          exact earlier child.sum (by simpa only [← total] using smaller) child rfl observation
        · simp only [dite_eq_right smaller]
    exact all word.sum word rfl observe
  exact Prod.ext source assembly

def GammaProgramEquation (candidate : List GammaNode → Int) : Prop :=
  ∀ word, candidate word = gammaCompilerStep word (fun next smaller => candidate next)

theorem gamma_program_equation_native : GammaProgramEquation gammaCompiler :=
  gamma_compiler_equation

theorem gamma_program_equation_unique (candidate : List GammaNode → Int)
    (specified : GammaProgramEquation candidate) : candidate = gammaCompiler := by
  funext word
  have all : ∀ size word, word.length = size → candidate word = gammaCompiler word := by
    intro size
    induction size using Nat.strong_induction_on with
    | h size earlier =>
      intro word total
      rw [specified word, gamma_compiler_equation word]
      apply congrArg (gammaCompilerStep word)
      funext next smaller
      exact earlier next.length (by simpa only [← total] using smaller) next rfl
  exact all word.length word rfl

/-- The total equations exclude an incorrect constant implementation already
at the empty input; this is a nonvacuity control, not finite-case evidence for
the uniqueness results above. -/
theorem scc_program_equations_reject_zero :
    ¬ SCCProgramEquations (fun _ _ _ _ => 0, fun _ _ _ _ => 0) := by
  intro specified
  have contradiction := specified.1 (fun _ _ => 0) (fun _ => 0) [] (fun _ => 1)
  norm_num [electionSourceStep] at contradiction

end ReducibleFlow.Statement

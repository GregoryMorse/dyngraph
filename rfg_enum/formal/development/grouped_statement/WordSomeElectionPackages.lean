module
public import WordSomeElectionModels
public import GammaWordCompilerPackages
public import SomeElectionCompilerPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem word_some_primitive_agrees (word : List Nat) : wordSomePrimitive word = compiledSomePrimitive word := by
  unfold wordSomePrimitive compiledSomePrimitive
  split
  · rename_i positive
    exact gamma_word_compiler_agrees _ (gamma_initial_word_valid word positive)
  · rfl

theorem word_some_fixed_agrees (word : List Nat) : wordSomeElectionFixed word = compiledSomeElectionFixed word := by
  unfold wordSomeElectionFixed compiledSomeElectionFixed
  rw [show wordSomePrimitive = compiledSomePrimitive from funext word_some_primitive_agrees]

theorem word_some_numerator_agrees (loops : Bool) (n : Nat) :
    wordSomeElectionNumerator loops n = compiledSomeElectionNumerator loops n := by
  unfold wordSomeElectionNumerator compiledSomeElectionNumerator
  simp only [word_some_fixed_agrees]

theorem word_some_election_specification_iff : WordSomeElectionSpecification ↔ CompiledSomeElectionSpecification := by
  constructor
  · intro h
    constructor
    · intro word valid
      exact (gamma_word_compiler_agrees word valid).symm.trans (h.gamma word valid)
    · intro word
      exact (word_some_primitive_agrees word).symm.trans (h.primitive word)
    · exact h.ordinary
    · intro V finite action
      exact (word_some_fixed_agrees _).symm.trans (h.fixed V action)
    · intro n loops
      exact (word_some_numerator_agrees loops n).symm.trans (h.classes n loops)
  · intro h
    constructor
    · intro word valid
      exact (gamma_word_compiler_agrees word valid).trans (h.gamma word valid)
    · intro word
      exact (word_some_primitive_agrees word).trans (h.primitive word)
    · exact h.ordinary
    · intro V finite action
      exact (word_some_fixed_agrees _).trans (h.fixed V action)
    · intro n loops
      exact (word_some_numerator_agrees loops n).trans (h.classes n loops)

end ReducibleFlow.Statement

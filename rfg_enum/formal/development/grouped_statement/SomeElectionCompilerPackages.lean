module
public import SomeElectionCompilerModels
public import GammaCompilerPackages
public import OrdinaryPrimitivePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem compiled_some_election_producer_join (word : List Nat) :
    compiledSomeElectionFixed word = electionPhysicalFixed .some word := by
  have primitive : compiledSomePrimitive = electionValidPrimitive .some := funext compiled_some_primitive_exact
  have ordinary : cOrdinaryPrimitive = electionOrdinaryPrimitive :=
    funext (fun period => funext (c_ordinary_primitive_exact period))
  rw [compiledSomeElectionFixed, primitive, ordinary]
  rfl

theorem compiled_some_election_package : CompiledSomeElectionSpecification := by
  refine ⟨gamma_compiler_exact, compiled_some_primitive_exact, c_ordinary_primitive_exact, ?_, ?_⟩
  · intro V finite action
    rw [compiled_some_election_producer_join]
    exact compact_election_package.fixed V action .some
  · intro n loops
    simp only [compiledSomeElectionNumerator, compiled_some_election_producer_join]
    exact compact_election_package.classes n .some loops

#print axioms compiled_some_election_package
end ReducibleFlow.Statement

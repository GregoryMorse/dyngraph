module
public import GammaCompilerModels
public import OrdinaryPrimitiveModels

/-! Closed some-election assembly. Both primitives are concrete arithmetic
producers: the six-table header recurrence and the strict-word Gamma compiler. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

/-- Complete two-colour source/assembly computation for some elections. -/
def compiledSomeElectionFixed (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive compiledSomePrimitive word

/-- Full conjugacy-class numerator, with the independent loop bit on every
permutation cycle when requested; the empty carrier is not excluded. -/
def compiledSomeElectionNumerator (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      compiledSomeElectionFixed (unrestrictedCycleProfileWord profile))

/-- Every positive, nonempty Gamma payload is produced correctly, and the
actual unit-payload some-election specialization counts all fixed graphs
and both loop-policy isomorphism classes at every order. -/
structure CompiledSomeElectionSpecification : Prop where
  gamma : ∀ word, GammaWordValid word → gammaCompiler word = gammaNumericCensus word
  primitive : ∀ word, compiledSomePrimitive word = electionValidPrimitive .some word
  ordinary : ∀ period word, cOrdinaryPrimitive period word = electionOrdinaryPrimitive period word
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V),
    compiledSomeElectionFixed (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph .some action) : Int)
  classes : ∀ n loops, compiledSomeElectionNumerator loops n =
    ((electionPhysicalOrbitNumber .some loops n * n.factorial : Nat) : Int)

end ReducibleFlow.Statement

module
public import GammaWordCompilerModels
public import SomeElectionCompilerModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
attribute [local instance] cycle_partition_finite

def wordSomePrimitive (word : List Nat) : Int :=
  if ∀ d ∈ word, 0 < d then gammaWordCompiler (electionT2EqInitial word) else 0

def wordSomeElectionFixed (word : List Nat) : Int :=
  electionFixedFunctional cOrdinaryPrimitive wordSomePrimitive word

def wordSomeElectionNumerator (loops : Bool) (n : Nat) : Int :=
  populationSum (fun parts : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n parts
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      wordSomeElectionFixed (unrestrictedCycleProfileWord profile))

/-- The complete original five-clause producer contract, with a direct
word/determinant implementation of the same valid-input Gamma arithmetic. -/
structure WordSomeElectionSpecification : Prop where
  gamma : ∀ word, GammaWordValid word → gammaWordCompiler word = gammaNumericCensus word
  primitive : ∀ word, wordSomePrimitive word = electionValidPrimitive .some word
  ordinary : ∀ period word, cOrdinaryPrimitive period word = electionOrdinaryPrimitive period word
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V),
    wordSomeElectionFixed (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph .some action) : Int)
  classes : ∀ n loops, wordSomeElectionNumerator loops n =
    ((electionPhysicalOrbitNumber .some loops n * n.factorial : Nat) : Int)

end ReducibleFlow.Statement

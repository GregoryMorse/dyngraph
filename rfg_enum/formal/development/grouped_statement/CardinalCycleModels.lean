module
public import CardinalInventoryModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The complete rooted eight-equation construction and its physical
coefficient and cutoff laws, using ordinary cycle cardinalities. -/
structure CardinalCycleSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, cRootedCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0)

/-- All eleven physical bare-series fibers and their original algebra.
Canonical coefficients and cutoff consistency follow from this same law. -/
structure CardinalBareGraphSpecification : Prop where
  algebra : BareAlgebraSpecification
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<bound → ∀ q, bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount action q : Int) (numericCycleCentralizerFactor profile) else 0)

/-- The complete signed block producer, not a caller-supplied block table.
The series contract is retained, including all its canonical/overflow cases. -/
structure CardinalBareBlockSpecification : Prop where
  series : CardinalBareGraphSpecification
  normalization : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<bound → bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount action : Int) (numericCycleCentralizerFactor profile) else 0)

/-- Actual strong, loopless, every-root graphs fixed by the given
permutation, without choosing a special representative of its cycle type. -/
def cardinalUnpointedFixed {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph V (fun _ => True) //
    PermutationInvariant action graph.val}

/-- The complete block-tree contract, with physical coefficients for every
finite action rather than one chosen canonical cycle permutation. -/
structure CardinalBlockTreeSpecification (block : Nat → CycleFunctional) : Prop where
  convergence : ∀ bound, blockTreeRoot block bound=cArticulation bound
  coefficient : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<numericCycleProfileWeight profile → numericCycleProfileWeight profile≤bound →
      blockTreeIndex block bound
        (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=
          mkRat (cardinalUnpointedFixed action : Int) (numericCycleCentralizerFactor profile))
  compatible : ∀ first last profile, 0<numericCycleProfileWeight profile →
    numericCycleProfileWeight profile≤first → numericCycleProfileWeight profile≤last →
      blockTreeIndex block first (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=
        blockTreeIndex block last (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)
  specialization : ∀ bound, blockTreeDerangement block bound=cKillFirst (blockTreeIndex block bound)
  derangement : CardinalInventoryLaw (fun action profile =>
    ∀ bound, 0<numericCycleProfileWeight profile → numericCycleProfileWeight profile≤bound →
      profile.multiplicity 1=0 →
        blockTreeDerangement block bound
          (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=
            mkRat (cardinalUnpointedFixed action : Int) (numericCycleCentralizerFactor profile))

/-- Both columns of the same complete block, genuine pointing, full
dissymmetry and the one-pass derangement specialization remain unchanged. -/
structure CardinalBareUnpointedSpecification : Prop where
  blocks : CardinalBareBlockSpecification
  blockTree : CardinalBlockTreeSpecification bareCompleteBlock

end ReducibleFlow.Statement

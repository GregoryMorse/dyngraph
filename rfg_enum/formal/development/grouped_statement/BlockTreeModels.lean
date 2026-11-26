module
public import NetworkOwnerModels
public import NetworkIncidenceModels
public import UnpointedFunctionalModels

/-! Shared mathematical block-tree operations. The block operand is a
parameter of these generic operators, never a field of the counting machine.
The principal proposition below instantiates it by the complete closed
bare/R/M/RM program. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- One closed signed block index; only R's ownership vocabulary differs
from the previously proved common-algebra program. -/
def networkDirectBlockIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  cAdd bound [cCountIndex bound cBareBlockCount,
    cCountIndex bound (networkDirectRingCount machine),
    cCountIndex bound (networkMarkedTotal machine),
    cScale bound (-1) (cCountIndex bound (networkIncidenceCount machine))]

/-- The ordinary block body and its derivative in the first power sum use
the same input program and the correct containing orders. -/
def blockTreeBody (block : Nat → CycleFunctional) (pointed : Bool) (bound : Nat) : CycleFunctional :=
  Bool.casesOn pointed (block bound) (cPoint bound (block (bound+1)))

/-- One rooted block-tree substitution. -/
def blockTreeStep (block : Nat → CycleFunctional) (bound : Nat) (root : CycleFunctional) : CycleFunctional :=
  cMul bound cX (cSet bound (cCompose bound (blockTreeBody block true bound) root))

/-- N+1 finite substitutions from zero at containing order N. -/
def blockTreeRoot (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  cIterate (blockTreeStep block bound) (bound+1)

/-- Full dissymmetry: rooted + block - rooted/block incidence. -/
def blockTreeIndex (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  let root := blockTreeRoot block bound
  cAdd bound [root, cCompose bound (blockTreeBody block false bound) root,
    cScale bound (-1) (cMul bound root (cCompose bound (blockTreeBody block true bound) root))]

/-- The one-pass fixed-point-free specialization retains every higher
Adams input; only the first power sum of the block is killed. -/
def blockTreeDerangement (block : Nat → CycleFunctional) (bound : Nat) : CycleFunctional :=
  cCompose bound (cKillFirst (block bound)) (cArticulation bound)

/-- All-order physical coefficient, convergence and refinement contracts
for the explicitly instantiated block program. No count is supplied to it. -/
structure BlockTreeSpecification (block : Nat → CycleFunctional) : Prop where
  convergence : ∀ bound, blockTreeRoot block bound = cArticulation bound
  coefficient : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound →
      blockTreeIndex block bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
        mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)
  compatible : ∀ first last profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ first → numericCycleProfileWeight profile ≤ last →
      blockTreeIndex block first (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
        blockTreeIndex block last (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)
  specialization : ∀ bound, blockTreeDerangement block bound = cKillFirst (blockTreeIndex block bound)
  derangement : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound → profile.multiplicity 1 = 0 →
      blockTreeDerangement block bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0) =
        mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)

/-- The complete finite-algebra program, with literal ownership R and the
closed shared S/SET/Gamma/M/RM computations, has the full unpointed semantics. -/
def DirectFiniteAlgebraUnpointedCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    (∀ mass, NetworkMassCorrect machine mass (networkRecursiveStage machine mass)) ∧
      BlockTreeSpecification (networkDirectBlockIndex machine)

end ReducibleFlow.Statement

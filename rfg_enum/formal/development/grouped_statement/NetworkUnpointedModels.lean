module
public import NetworkIncidenceModels
public import UnpointedFunctionalModels

/-! Full unpointed block-tree construction from the closed common-algebra
R/M/RM programs. No native state encoding or graph-count table is an input. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Bare block plus R plus M minus RM, through one rational partition sum. -/
def networkBlockIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  cAdd bound [cCountIndex bound cBareBlockCount,
    cCountIndex bound (networkRingCount machine),
    cCountIndex bound (networkMarkedTotal machine),
    cScale bound (-1) (cCountIndex bound (networkIncidenceCount machine))]

/-- The same block index and its genuine one-fixed-vertex derivative. -/
def networkBlockBody (machine : NetworkRecognizer) (pointed : Bool) (bound : Nat) : CycleFunctional :=
  Bool.casesOn pointed (networkBlockIndex machine bound)
    (cPoint bound (networkBlockIndex machine (bound+1)))

/-- One rooted articulation substitution, retaining every Adams input. -/
def networkRootStep (machine : NetworkRecognizer) (bound : Nat) (root : CycleFunctional) : CycleFunctional :=
  cMul bound cX (cSet bound (cCompose bound (networkBlockBody machine true bound) root))

/-- The finite N+1-step construction at containing order N. -/
def networkRootIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  cIterate (networkRootStep machine bound) (bound+1)

/-- Complete unpointed block-tree dissymmetry: root + block - incidence. -/
def networkUnpointedIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  let root := networkRootIndex machine bound
  cAdd bound [root, cCompose bound (networkBlockBody machine false bound) root,
    cScale bound (-1) (cMul bound root (cCompose bound (networkBlockBody machine true bound) root))]

/-- Literal one-pass fixed-point-free specialization B(0,X2,X3,...). -/
def networkDerangementIndex (machine : NetworkRecognizer) (bound : Nat) : CycleFunctional :=
  cCompose bound (cKillFirst (networkBlockIndex machine bound)) (cArticulation bound)

/-- Exact complete cycle coefficient of the constructed unpointed index. -/
def networkUnpointedCoefficient (machine : NetworkRecognizer) (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  networkUnpointedIndex machine bound (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)

/-- All-order correctness, cutoff invariance and derangement refinement of
the actual finite-algebra program, not a condition on supplied coefficients. -/
structure NetworkUnpointedSpecification (machine : NetworkRecognizer) : Prop where
  convergence : ∀ bound, networkRootIndex machine bound = cArticulation bound
  coefficient : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound → networkUnpointedCoefficient machine bound profile =
      mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)
  compatible : ∀ first last profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ first → numericCycleProfileWeight profile ≤ last →
      networkUnpointedCoefficient machine first profile = networkUnpointedCoefficient machine last profile
  specialization : ∀ bound, networkDerangementIndex machine bound = cKillFirst (networkUnpointedIndex machine bound)
  derangement : ∀ bound profile, 0 < numericCycleProfileWeight profile →
    numericCycleProfileWeight profile ≤ bound → profile.multiplicity 1 = 0 →
      networkDerangementIndex machine bound (fun word =>
        if word = unrestrictedCycleProfileWord profile then 1 else 0) =
      mkRat (cUnpointedFixed profile : Int) (numericCycleCentralizerFactor profile)

/-- One finite effective algebra supports the closed S/SET/Gamma recursion,
all physical fibers and the complete unpointed producer at every order. -/
def FiniteAlgebraUnpointedCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    (∀ mass, NetworkMassCorrect machine mass (networkRecursiveStage machine mass)) ∧
      NetworkUnpointedSpecification machine

end ReducibleFlow.Statement

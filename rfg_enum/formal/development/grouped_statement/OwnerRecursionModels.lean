module
public import OwnerJointModels

/-! Closed mass recursion using actual-joint/owner S and the literal SET
operator. No ownership histogram survives in these computational definitions. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- S reads only earlier Gamma stages through the proved strict guard. -/
def ownerStageSeries (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (exchange : Bool) (state : machine.State) : Nat :=
  ownerJointGuardedSeries machine profile (fun next smaller mode code =>
    (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode code) exchange state

/-- Current-mass S is already available when SET is computed. -/
def ownerStageBoundedSeries (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass) :
    NetworkBoundedLookup machine (numericCycleProfileWeight profile) := by
  classical
  exact fun next bounded mode state => if equal : numericCycleProfileWeight next = mass then
    ownerStageSeries machine mass previous next equal mode state
  else (previous (numericCycleProfileWeight next) (by omega)).series next rfl mode state

/-- SET reads bounded/current S and strictly earlier SET, exactly as before. -/
def ownerStageSets (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (exchange : Bool) (state : machine.State) : Nat :=
  networkGuardedSet machine profile (ownerStageBoundedSeries machine mass previous profile same)
    (fun next smaller mode code =>
      (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode code) exchange state

/-- Same-layer pole closure minus the disjoint S and UNIT corrections. -/
def ownerStageGamma (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (exchange : Bool) (state : machine.State) : Nat :=
  networkGammaCell machine mass exchange (ownerStageSeries machine mass previous profile same exchange)
    (ownerStageSets machine mass previous profile same exchange) state

/-- The complete arithmetic stage contains no graph-count invocation. -/
def ownerMassStep (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass) : NetworkMassStage machine mass where
  series := ownerStageSeries machine mass previous
  sets := ownerStageSets machine mass previous
  gamma := ownerStageGamma machine mass previous

/-- One uniform well-founded program for all private masses. -/
def ownerRecursiveStage (machine : NetworkRecognizer) : (mass : Nat) → NetworkMassStage machine mass :=
  WellFounded.fix Nat.lt_wfRel.wf (ownerMassStep machine)

/-- Query the computed S column at its actual mass. -/
def ownerSeriesEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (ownerRecursiveStage machine (numericCycleProfileWeight profile)).series profile rfl mode state

/-- Query the computed SET column at its actual mass. -/
def ownerSetEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (ownerRecursiveStage machine (numericCycleProfileWeight profile)).sets profile rfl mode state

/-- Query the computed Gamma column at its actual mass. -/
def ownerGammaEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (ownerRecursiveStage machine (numericCycleProfileWeight profile)).gamma profile rfl mode state

/-- A finite effective algebra makes this owner-only program count every
physical S/SET/Gamma fiber at all masses and both pole actions. -/
def UniformOwnerNetworkCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    ∀ mass, NetworkMassCorrect machine mass (ownerRecursiveStage machine mass)

end ReducibleFlow.Statement

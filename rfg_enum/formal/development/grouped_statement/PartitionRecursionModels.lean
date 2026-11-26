module
public import PartitionSetModels
public import OwnerRecursionModels

/-! Closed S/SET/Gamma recursion with actual joints and direct partition
substitution. SET reads bounded S only, not an earlier SET layer. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Direct SET from S already computed at every mass up to this one. -/
def partitionStageSets (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (exchange : Bool) (state : machine.State) : Nat :=
  partitionGuardedSet machine profile (ownerStageBoundedSeries machine mass previous profile same) exchange state

/-- Same-layer full pole closure, minus exactly the disjoint S and UNIT parts. -/
def partitionStageGamma (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass)
    (profile : NumericCycleProfile) (same : numericCycleProfileWeight profile = mass)
    (exchange : Bool) (state : machine.State) : Nat :=
  networkGammaCell machine mass exchange (ownerStageSeries machine mass previous profile same exchange)
    (partitionStageSets machine mass previous profile same exchange) state

/-- S precedes direct SET, which precedes Gamma in one arithmetic stage. -/
def partitionMassStep (machine : NetworkRecognizer) (mass : Nat) (previous : NetworkPriorStages machine mass) :
    NetworkMassStage machine mass where
  series := ownerStageSeries machine mass previous
  sets := partitionStageSets machine mass previous
  gamma := partitionStageGamma machine mass previous

/-- A single uniform well-founded recursion, with no external graph counts. -/
def partitionRecursiveStage (machine : NetworkRecognizer) : (mass : Nat) → NetworkMassStage machine mass :=
  WellFounded.fix Nat.lt_wfRel.wf (partitionMassStep machine)

/-- Computed S at the actual mass of the requested profile. -/
def partitionSeriesEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (partitionRecursiveStage machine (numericCycleProfileWeight profile)).series profile rfl mode state

/-- Computed direct SET at the actual mass of the requested profile. -/
def partitionSetEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (partitionRecursiveStage machine (numericCycleProfileWeight profile)).sets profile rfl mode state

/-- Computed Gamma at the actual mass of the requested profile. -/
def partitionGammaEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (partitionRecursiveStage machine (numericCycleProfileWeight profile)).gamma profile rfl mode state

/-- One finite algebra makes the new program equal every physical fiber,
at all masses, both pole modes, and every state, including empty stock. -/
def UniformPartitionNetworkCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    ∀ mass, NetworkMassCorrect machine mass (partitionRecursiveStage machine mass)

end ReducibleFlow.Statement

module
public import NetworkSetModels
public import NetworkPhysicalModels

/-! Closed simultaneous counting program over a finite constructor algebra.
No table is supplied by an oracle: every stage is a literal finite operator
over earlier mass layers, with S before SET before Gamma at the same mass. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- One private-mass layer, retaining both pole actions and all states. -/
structure NetworkMassStage (machine : NetworkRecognizer) (mass : Nat) where
  series : (profile : NumericCycleProfile) → numericCycleProfileWeight profile = mass → Bool → machine.State → Nat
  sets : (profile : NumericCycleProfile) → numericCycleProfileWeight profile = mass → Bool → machine.State → Nat
  gamma : (profile : NumericCycleProfile) → numericCycleProfileWeight profile = mass → Bool → machine.State → Nat

/-- The only recursive input consists of strictly smaller layers. -/
abbrev NetworkPriorStages (machine : NetworkRecognizer) (mass : Nat) :=
  (smaller : Nat) → smaller < mass → NetworkMassStage machine smaller

/-- S at the current mass uses only earlier Gamma. -/
def networkStageSeries (machine : NetworkRecognizer) (mass : Nat)
    (previous : NetworkPriorStages machine mass) (profile : NumericCycleProfile)
    (same : numericCycleProfileWeight profile = mass) (exchange : Bool) (state : machine.State) : Nat :=
  networkGuardedSeries machine profile (fun next smaller mode code =>
    (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).gamma next rfl mode code)
    exchange state

/-- Bounded S can use this stage's already computed S column. -/
def networkStageBoundedSeries (machine : NetworkRecognizer) (mass : Nat)
    (previous : NetworkPriorStages machine mass) (profile : NumericCycleProfile)
    (same : numericCycleProfileWeight profile = mass) :
    NetworkBoundedLookup machine (numericCycleProfileWeight profile) := by
  classical
  exact fun next bounded mode state => if equal : numericCycleProfileWeight next = mass then
    networkStageSeries machine mass previous next equal mode state
  else (previous (numericCycleProfileWeight next) (by omega)).series next rfl mode state

/-- SET reads current/bounded S but only earlier SET. -/
def networkStageSets (machine : NetworkRecognizer) (mass : Nat)
    (previous : NetworkPriorStages machine mass) (profile : NumericCycleProfile)
    (same : numericCycleProfileWeight profile = mass) (exchange : Bool) (state : machine.State) : Nat :=
  networkGuardedSet machine profile (networkStageBoundedSeries machine mass previous profile same)
    (fun next smaller mode code =>
      (previous (numericCycleProfileWeight next) (Nat.lt_of_lt_of_eq smaller same)).sets next rfl mode code)
    exchange state

/-- The same-layer Gamma correction is applied only after S and SET. -/
def networkStageGamma (machine : NetworkRecognizer) (mass : Nat)
    (previous : NetworkPriorStages machine mass) (profile : NumericCycleProfile)
    (same : numericCycleProfileWeight profile = mass) (exchange : Bool) (state : machine.State) : Nat :=
  networkGammaCell machine mass exchange (networkStageSeries machine mass previous profile same exchange)
    (networkStageSets machine mass previous profile same exchange) state

/-- A complete numeric mass step, with no graph-cardinality call. -/
def networkMassStep (machine : NetworkRecognizer) (mass : Nat)
    (previous : NetworkPriorStages machine mass) : NetworkMassStage machine mass where
  series := networkStageSeries machine mass previous
  sets := networkStageSets machine mass previous
  gamma := networkStageGamma machine mass previous

/-- Unfuelled uniform recursion on natural private mass. This is the actual
program; it is not a supplied family of algorithms indexed by order. -/
def networkRecursiveStage (machine : NetworkRecognizer) : (mass : Nat) → NetworkMassStage machine mass :=
  WellFounded.fix Nat.lt_wfRel.wf (networkMassStep machine)

/-- Unrestricted query to the corresponding computed mass layer. -/
def networkSeriesEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (networkRecursiveStage machine (numericCycleProfileWeight profile)).series profile rfl mode state

/-- The computed SET query, with no special finite frontier constants. -/
def networkSetEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (networkRecursiveStage machine (numericCycleProfileWeight profile)).sets profile rfl mode state

/-- The computed Gamma query, with both pole actions retained. -/
def networkGammaEvaluator (machine : NetworkRecognizer) : NetworkLookup machine :=
  fun profile mode state => (networkRecursiveStage machine (numericCycleProfileWeight profile)).gamma profile rfl mode state

/-- The program's three columns count the literal physical fixed-graph
fibers. Nat.card occurs in this correctness assertion, never in the program. -/
structure NetworkMassCorrect (machine : NetworkRecognizer) (mass : Nat)
    (stage : NetworkMassStage machine mass) : Prop where
  series : ∀ profile same mode state, stage.series profile same mode state =
    networkPhysicalSeries machine (numericCycleProfilePermutation profile) mode state
  sets : ∀ profile same mode state, stage.sets profile same mode state =
    networkPhysicalSet machine (numericCycleProfilePermutation profile) mode state
  gamma : ∀ profile same mode state, stage.gamma profile same mode state =
    networkPhysicalGamma machine (numericCycleProfilePermutation profile) mode state

/-- One finite algebra makes the complete explicit all-mass program count
the exact physical S/SET/Gamma populations, alongside its algebraic and
graph-semantic guarantees. No small-state compression is assumed. -/
def UniformFiniteNetworkCounting : Prop := ∃ machine : NetworkRecognizer,
  NetworkAlgebraLaws machine ∧ NetworkAlgebraSemantics machine ∧ NetworkPhysicalSpecification machine ∧
    ∀ mass, NetworkMassCorrect machine mass (networkRecursiveStage machine mass)

end ReducibleFlow.Statement

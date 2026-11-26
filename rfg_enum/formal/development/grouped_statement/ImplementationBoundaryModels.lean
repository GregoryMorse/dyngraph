module
public import StandardStatisticsModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

/-- Original mathematical laws, with only the explicitly audited implementation laws separated. -/
structure MathematicalLayerSpecification : Prop where
  column : ∀ {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F),
    layerBooleanFactor profile bits=if LayerColumnGood profile bits then 1 else 0
  configurations : ∀ {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int),
    factoredLayerKernel vertices frees profiles weight=layerGoodMass vertices frees profiles weight
  prefixGraphs : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    factoredLayerPrefix cones frees plan weight=layerPrefixMass cones frees plan weight
  whole : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (∀ c, ¬allowed c → ∃ a, forest.val a=some c) →
      factoredLayerWhole cones frees forest ret weight=layerAssemblyMass cones frees forest allowed ret weight
  invalid : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (¬∀ c, ¬allowed c → ∃ a, forest.val a=some c) → layerAssemblyMass cones frees forest allowed ret weight=0
  evaluator : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    factoredLayerEvaluator cones frees forest allowed ret weight=layerAssemblyMass cones frees forest allowed ret weight
  count : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F),
    factoredLayerEvaluator cones frees forest allowed ret (fun _ => 1)=(Nat.card (FixedFocusLevelAssembly forest allowed ret) : Int)

/-- Original mathematical laws, with only the explicitly audited implementation laws separated. -/
structure MathematicalPlainSpecification : Prop where
  initial : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    (cache : LayerPlainProductionCacheData C) key,
    populationTowerScalarFuel cones focus 0 cache key=scalarTerminalValue cones cache key
  successor : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    fuel (cache : LayerPlainProductionCacheData C) key,
    populationTowerScalarFuel cones focus (fuel+1) cache key=scalarTerminalValue cones cache key+
      populationTowerScalarStep cones focus cache (populationTowerScalarFuel cones focus fuel) key
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key,
    populationTowerPlainRoot cones frees forest allowed ret key=
      layerAssemblyMass cones frees forest allowed ret (plainOutputWeight cones frees ret key)

/-- Original mathematical laws, with only the explicitly audited implementation laws separated. -/
structure MathematicalRefinedSpecification : Prop where
  initial : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    width (cache : DenseRefinedCache C) key histogram,
    denseRefinedFuel cones focus width 0 cache key histogram=denseTerminalValue cones width cache key histogram
  successor : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C)
    width fuel (cache : DenseRefinedCache C) key histogram,
    denseRefinedFuel cones focus width (fuel+1) cache key histogram=denseTerminalValue cones width cache key histogram+
      denseRefinedStep cones focus width cache (denseRefinedFuel cones focus width fuel) key histogram
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key histogram,
    denseRefinedRootValue cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram)

/-- Original mathematical laws, with only the explicitly audited implementation laws separated. -/
structure MathematicalRecursiveSpecification : Prop where
  recurrence : ∀ dimension marks children returned target,
    populationTowerLevelValue dimension marks children returned target=
      populationTowerLevelStep populationTowerLevelValue dimension marks children returned target
  smaller : ∀ dimension marks children returned target (first second : RecursiveLevelLookup),
    (∀ size, size<dimension → ∀ a b flag key, first size a b flag key=second size a b flag key) →
    populationTowerLevelStep first dimension marks children returned target=
      populationTowerLevelStep second dimension marks children returned target
  invalid : ∀ dimension marks children returned target,
    ¬ marks+children+bitValue returned≤dimension → populationTowerLevelValue dimension marks children returned target=0
  graph : ∀ {V : Type u} (listing : FiniteListing V) {h : V} {marks children : V → Prop} {ret : Option V},
    LevelSlotColorSpec h marks children ret →
    ∀ target : LevelFiniteRefinedKey (listing.elements.length-1) (selectionSize listing.elements children),
    Nat.card {graph : LevelMarkedFlatGraph V h (fun vertex => marks vertex ∨ children vertex) ret //
      levelActualRefinedKeySelection listing h children ret (levelFiniteRefinedEntry target)
        (levelFiniteRefinedHistogram target) (levelFiniteRefinedReturn target) graph.val}=
      populationTowerLevelValue (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome target
  named : ∀ dimension marks children returned word returnIn,
    populationTowerNamedCoefficient dimension marks children returned word returnIn=
      towerLevelCoefficient dimension marks children returned word returnIn
  root : ∀ vertices children marks degrees,
    populationTowerRootLevelCoefficient vertices children marks degrees=towerRootCoefficient vertices children marks degrees
  orbit_positive : ∀ {dimension children : Nat} (word : LevelChildDegreeWord dimension children),
    0<recursiveWordMultiplicity word
  exact_division : ∀ dimension marks children returned word returnIn,
    marks+children+bitValue returned≤dimension → recursiveWordMultiplicity word ∣
      populationTowerLevelMarginal dimension marks children returned (recursiveChildReturnCheck word returnIn)

/-- Original mathematical laws, with only the explicitly audited implementation laws separated. -/
structure MathematicalClosedTowerSpecification : Prop where
  recurrence : ∀ size marks entry depth hist,
    populationClosedTowerW size marks entry depth hist=populationClosedTowerStep populationClosedTowerW size marks entry depth hist
  smaller : ∀ size marks entry, bitValue entry≤marks ∧ marks+bitValue (!entry)≤size →
    ∀ loop : MarkedTowerNumericReturnedProfileLoop (size-marks-bitValue (!entry)+1) (marks-bitValue entry),
      ∀ row ∈ loop.children,row.1<size
  returned : ∀ {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat),
    Nat.card (ClosedTowerReturnedStock vertices entry marks depth hist)=
      populationClosedTowerW vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist
  core : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerGraphs C header marks)=populationClosedTowerCore
      (closedTowerPoolSize vertices header marks false) (closedTowerPoolSize vertices header marks true)
  rootDivisible : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (sigma arity sing : Nat),
    let plain := closedTowerPoolSize vertices header marks false
    let proper := closedTowerPoolSize vertices header marks true
    sigma<proper+1 → arity<proper+1 → sing<plain+1 → populationClosedTowerRootNumerator plain proper sigma arity sing % arity.factorial=0

/-- All 24 principal subjects; all graph/count/recurrence and algorithm claims remain. -/
structure MathematicalStatisticsSpecification : Prop where
  normalForm : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T →
        PartitionNormal E T → T=N) ∧ (PartitionOneCell N ↔ HasUnpointedHeader E)
  someComponents : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  everyComponents : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    NonSourceElectionRegions E ∧
      ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h
  moments : MomentSpecification
  labeledElections : ∀ mode, ∃ B D, ElectionSpecification mode B D
  massRecurrence : MassSpecification
  massEvaluation : GroupedMassEvaluationSpecification
  twoProtectedRoots : ClosedTwoHeaderSpecification
  gamma : GammaPhysicalSpecification
  determinant : StandardGammaDeterminantSpecification
  someProducer : CompiledSomeElectionSpecification
  everyProducer : BareEveryElectionSpecification
  core : QuotientCoreCountingSpecification.{u,v}
  levels : LevelConjunctionSpecification.{u}
  dagTables : DagCoverageSpecification ∧ RefinedDagSpecification
  flatMaster : FlatMasterSpecification.{u}
  refinedLifts : ScalarRefinedLiftSpecification.{u,v,w}
  focusOrbits : FocusOrbitSpecification.{u,v}
  layerSieve : MathematicalLayerSpecification.{u,v,w}
  plainTransfer : MathematicalPlainSpecification.{u}
  refinedTransfer : MathematicalRefinedSpecification.{u}
  recursiveLevels : MathematicalRecursiveSpecification.{u}
  physicalTowers : TowerPopulationSpecification.{u}
  closedTowers : MathematicalClosedTowerSpecification

end ReducibleFlow.Statement

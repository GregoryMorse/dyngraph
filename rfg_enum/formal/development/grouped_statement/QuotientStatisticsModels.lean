module
/- Whole statistics/elections subject with exact-fiber core coordinates. -/
public import StatisticsElectionModels
public import PopulationClosedTowerModels
public import PopulationRecursiveModels
public import PopulationPlainModels
public import PopulationRefinedModels
public import QuotientCoreModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

/-- The full 24-clause statistics/elections subject, with plain and refined
transfer, recursive levels and towers sharing compact finite-sum arithmetic.
Every clause has the original mathematical meaning, by a whole-package iff. -/
structure QuotientStatisticsSpecification : Prop where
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
  determinant : GammaDeterminantSpecification
  someProducer : CompiledSomeElectionSpecification
  everyProducer : BareEveryElectionSpecification
  core : QuotientCoreCountingSpecification.{u,v}
  levels : LevelConjunctionSpecification.{u}
  dagTables : DagCoverageSpecification ∧ RefinedDagSpecification
  flatMaster : FlatMasterSpecification.{u}
  refinedLifts : RefinedLiftSpecification.{u,v,w}
  focusOrbits : FocusOrbitSpecification.{u,v}
  layerSieve : LayerSieveSpecification.{u,v,w}
  plainTransfer : PopulationTowerPlainSpecification.{u}
  refinedTransfer : PopulationSharedRefinedSpecification.{u}
  recursiveLevels : PopulationTowerRecursiveSpecification.{u}
  physicalTowers : TowerPopulationSpecification.{u}
  closedTowers : PopulationClosedTowerSpecification

end ReducibleFlow.Statement

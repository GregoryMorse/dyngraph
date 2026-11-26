module
/- Whole statistics/elections subject with the exact histogram recurrence. -/
public import QuotientStatisticsModels
public import DenseHistogramSpecificationModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

/-- All 24 original clauses. The refined recurrence is expressed on its
exact histogram state quotient; the full semantic bridge includes native
arbitrary-continuation dependence and every other clause is unchanged. -/
structure DenseStatisticsSpecification : Prop where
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
  refinedTransfer : DenseHistogramSpecification.{u}
  recursiveLevels : PopulationTowerRecursiveSpecification.{u}
  physicalTowers : TowerPopulationSpecification.{u}
  closedTowers : PopulationClosedTowerSpecification

end ReducibleFlow.Statement

module
public import GeometryModels
public import GroupedMassEvaluation
public import ClosedTwoHeaderMass
public import GammaDeterminantModels
public import GammaPhysicalModels
public import SomeElectionCompilerModels
public import BareEveryElectionModels
public import CoreCountingModels
public import LevelConjunctionModels
public import FlatMasterModels
public import RefinedLiftModels
public import FocusOrbitModels
public import LayerSieveModels
public import PlainTransferModels
public import RefinedTransferModels
public import RecursiveLevelSpecification
public import ClosedTowerModels
public import TowerPopulationModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u v w

/-- All principal statistics/elections mathematics together: the actual
graph characterizations and moments, both weighted contraction engines,
Gamma/determinants, closed producers for BOTH election modes, and the
complete core/level/tower/focus/layered counting contracts. This is a
mathematical subject, not a claim about CPython or memo-table performance. -/
structure StatisticsElectionSpecification : Prop where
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
  core : CoreCountingSpecification.{u,v}
  levels : LevelConjunctionSpecification.{u}
  dagTables : DagCoverageSpecification ∧ RefinedDagSpecification
  flatMaster : FlatMasterSpecification.{u}
  refinedLifts : RefinedLiftSpecification.{u,v,w}
  focusOrbits : FocusOrbitSpecification.{u,v}
  layerSieve : LayerSieveSpecification.{u,v,w}
  plainTransfer : PlainTransferSpecification.{u}
  refinedTransfer : RefinedTransferSpecification.{u}
  recursiveLevels : RecursiveLevelSpecification.{u}
  physicalTowers : TowerPopulationSpecification.{u}
  closedTowers : ClosedTowerSpecification

end ReducibleFlow.Statement

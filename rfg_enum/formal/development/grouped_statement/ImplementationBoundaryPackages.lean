module
public import ImplementationBoundaryModels
public import ImplementationBoundarySupportModels
public import StandardStatisticsPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v w

theorem implementation_boundary_layerSieve : FactoredLayerSpecification.{u,v,w} ↔
    MathematicalLayerSpecification.{u,v,w} ∧ LayerImplementationLaws.{u,v} := by
  constructor
  · intro h
    exact ⟨⟨h.column, h.configurations, h.prefixGraphs, h.whole, h.invalid, h.evaluator, h.count⟩, ⟨h.sourceRows⟩⟩
  · rintro ⟨principal, support⟩
    exact ⟨principal.column, principal.configurations, principal.prefixGraphs, support.sourceRows, principal.whole, principal.invalid, principal.evaluator, principal.count⟩

theorem implementation_boundary_plainTransfer : PopulationTowerPlainSpecification.{u} ↔
    MathematicalPlainSpecification.{u} ∧ PlainImplementationLaws.{u} := by
  constructor
  · intro h
    exact ⟨⟨by intros; rfl, by intros; rfl, h.root⟩, ⟨h.recurrence, h.fuel, h.smaller⟩⟩
  · rintro ⟨principal, support⟩
    exact ⟨support.recurrence, support.fuel, support.smaller, principal.root⟩

theorem implementation_boundary_refinedTransfer : DenseHistogramSpecification.{u} ↔
    MathematicalRefinedSpecification.{u} ∧ RefinedImplementationLaws.{u} := by
  constructor
  · intro h
    exact ⟨⟨by intros; rfl, by intros; rfl, h.root⟩, ⟨h.recurrence, h.fuel, h.smaller⟩⟩
  · rintro ⟨principal, support⟩
    exact ⟨support.recurrence, support.fuel, support.smaller, principal.root⟩

theorem implementation_boundary_recursiveLevels : PopulationTowerRecursiveSpecification.{u} ↔
    MathematicalRecursiveSpecification.{u} ∧ RecursiveImplementationLaws := by
  constructor
  · intro h
    exact ⟨⟨h.recurrence, h.smaller, h.invalid, h.graph, h.named, h.root, h.orbit_positive, h.exact_division⟩, ⟨h.fuel⟩⟩
  · rintro ⟨principal, support⟩
    exact ⟨principal.recurrence, principal.smaller, support.fuel, principal.invalid, principal.graph, principal.named, principal.root, principal.orbit_positive, principal.exact_division⟩

theorem implementation_boundary_closedTowers : PopulationClosedTowerSpecification ↔
    MathematicalClosedTowerSpecification ∧ ClosedTowerImplementationLaws := by
  constructor
  · intro h
    exact ⟨⟨h.recurrence, h.smaller, h.returned, h.core, h.rootDivisible⟩, ⟨h.fuel⟩⟩
  · rintro ⟨principal, support⟩
    exact ⟨principal.recurrence, support.fuel, principal.smaller, principal.returned, principal.core, principal.rootDivisible⟩

theorem implementation_boundary_full : StandardStatisticsSpecification.{u,v,w} ↔
    MathematicalStatisticsSpecification.{u,v,w} ∧ StatisticsImplementationLaws.{u,v} := by
  constructor
  · intro h
    constructor
    · exact {
        normalForm := h.normalForm
        someComponents := h.someComponents
        everyComponents := h.everyComponents
        moments := h.moments
        labeledElections := h.labeledElections
        massRecurrence := h.massRecurrence
        massEvaluation := h.massEvaluation
        twoProtectedRoots := h.twoProtectedRoots
        gamma := h.gamma
        determinant := h.determinant
        someProducer := h.someProducer
        everyProducer := h.everyProducer
        core := h.core
        levels := h.levels
        dagTables := h.dagTables
        flatMaster := h.flatMaster
        refinedLifts := h.refinedLifts
        focusOrbits := h.focusOrbits
        layerSieve := (implementation_boundary_layerSieve.mp h.layerSieve).1
        plainTransfer := (implementation_boundary_plainTransfer.mp h.plainTransfer).1
        refinedTransfer := (implementation_boundary_refinedTransfer.mp h.refinedTransfer).1
        recursiveLevels := (implementation_boundary_recursiveLevels.mp h.recursiveLevels).1
        physicalTowers := h.physicalTowers
        closedTowers := (implementation_boundary_closedTowers.mp h.closedTowers).1
      }
    · exact {
        layerSieve := (implementation_boundary_layerSieve.mp h.layerSieve).2
        plainTransfer := (implementation_boundary_plainTransfer.mp h.plainTransfer).2
        refinedTransfer := (implementation_boundary_refinedTransfer.mp h.refinedTransfer).2
        recursiveLevels := (implementation_boundary_recursiveLevels.mp h.recursiveLevels).2
        closedTowers := (implementation_boundary_closedTowers.mp h.closedTowers).2
      }
  · rintro ⟨principal, support⟩
    exact {
      normalForm := principal.normalForm
      someComponents := principal.someComponents
      everyComponents := principal.everyComponents
      moments := principal.moments
      labeledElections := principal.labeledElections
      massRecurrence := principal.massRecurrence
      massEvaluation := principal.massEvaluation
      twoProtectedRoots := principal.twoProtectedRoots
      gamma := principal.gamma
      determinant := principal.determinant
      someProducer := principal.someProducer
      everyProducer := principal.everyProducer
      core := principal.core
      levels := principal.levels
      dagTables := principal.dagTables
      flatMaster := principal.flatMaster
      refinedLifts := principal.refinedLifts
      focusOrbits := principal.focusOrbits
      layerSieve := implementation_boundary_layerSieve.mpr ⟨principal.layerSieve, support.layerSieve⟩
      plainTransfer := implementation_boundary_plainTransfer.mpr ⟨principal.plainTransfer, support.plainTransfer⟩
      refinedTransfer := implementation_boundary_refinedTransfer.mpr ⟨principal.refinedTransfer, support.refinedTransfer⟩
      recursiveLevels := implementation_boundary_recursiveLevels.mpr ⟨principal.recursiveLevels, support.recursiveLevels⟩
      physicalTowers := principal.physicalTowers
      closedTowers := implementation_boundary_closedTowers.mpr ⟨principal.closedTowers, support.closedTowers⟩
    }

theorem mathematical_statistics_package : MathematicalStatisticsSpecification.{u,v,w} :=
  (implementation_boundary_full.mp standard_statistics_package).1

theorem statistics_implementation_laws : StatisticsImplementationLaws.{u,v} :=
  (implementation_boundary_full.{u,v,0}.mp standard_statistics_package.{u,v,0}).2

end ReducibleFlow.Statement

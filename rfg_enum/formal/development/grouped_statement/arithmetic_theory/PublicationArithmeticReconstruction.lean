module
public import PublicationArithmeticUnique
public import RebalancedCompanionPackages
public import CoreScopeReconstruction

@[expose] public section
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Literal reconstruction of all twenty original principal clauses. -/
theorem publication_arithmetic_reconstructs
    (normal : RootedNormalFormSpecification) (candidate : PublicationArithmetic) :
    UnifiedRecurrenceSpecification := by
  cases publication_arithmetic_unique candidate
  refine {
    normalForm := normal.normalForm
    someComponents := publicationArithmetic.claim_someComponents
    everyComponents := publicationArithmetic.claim_everyComponents
    moments := {
      binomial := publicationArithmetic.claim_moments_binomial
      inversion := publicationArithmetic.claim_moments_inversion
      noSingleHeader := publicationArithmetic.claim_moments_noSingleHeader
      singletonClassEmpty := publicationArithmetic.claim_moments_singletonClassEmpty
      somewhereCount := publicationArithmetic.claim_moments_somewhereCount
      oneRoot := publicationArithmetic.claim_moments_oneRoot
      allRoots := publicationArithmetic.claim_moments_allRoots
      everywhereClass := publicationArithmetic.claim_moments_everywhereClass
      total := publicationArithmetic.claim_moments_total
    }
    labeledElections := by
      intro mode
      obtain ⟨B, D, h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := publicationArithmetic.claim_labeledElections mode
      exact ⟨B, D, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    massRecurrence := {
      recurrence := publicationArithmetic.claim_massRecurrence_recurrence
      decreases := publicationArithmetic.claim_massRecurrence_decreases
      singleton := publicationArithmetic.claim_massRecurrence_singleton
      unit := publicationArithmetic.claim_massRecurrence_unit
    }
    gamma := {
      recurrence := publicationArithmetic.claim_gamma_recurrence
      decreases := publicationArithmetic.claim_gamma_decreases
    }
    determinant := publicationArithmetic.claim_determinant
    producers := {
      gamma := publicationArithmetic.claim_producers_gamma
      integral := fun word => (publicationArithmetic.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.bareEveryWordFraction.property word).2
      primitive := publicationArithmetic.claim_producers_primitive
      ordinary := publicationArithmetic.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.cOrdinaryPrimitive.property
      fixed := publicationArithmetic.claim_producers_fixed
      classes := publicationArithmetic.claim_producers_classes
    }
    massKernel := {
      exact := publicationArithmetic.arithmeticPrefix.arithmeticPrefix.groupedMassKernel.property
      above := publicationArithmetic.claim_massKernel_above
      singleton := publicationArithmetic.claim_massKernel_singleton
    }
    massCount := publicationArithmetic.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.groupedHeaderMass.property
    massUnit := publicationArithmetic.claim_massUnit
    terminalStructure := {
      structureTheorem := publicationArithmetic.claim_terminalStructure_structureTheorem
      count := publicationArithmetic.claim_terminalStructure_count
    }
    terminalFans := {
      recurrence := publicationArithmetic.claim_terminalFans_recurrence
      decreases := publicationArithmetic.claim_terminalFans_decreases
      total := publicationArithmetic.claim_terminalFans_total
    }
    terminalCount := publicationArithmetic.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.closedFanTotal.property
    twoCount := publicationArithmetic.arithmeticPrefix.arithmeticPrefix.arithmeticPrefix.closedTwoHeaderMass.property
    twoAllLabels := publicationArithmetic.claim_twoAllLabels
    twoSecondMoment := publicationArithmetic.claim_twoSecondMoment
    twoRootRecurrence := {
      recurrence := publicationArithmetic.claim_twoRootRecurrence_recurrence
    }
  }

theorem publication_arithmetic_original_contract
    (normal : RootedNormalFormSpecification) (candidate : PublicationArithmetic) :
    RecurrenceCoreSpecification :=
  unified_recurrence_specification_iff.mp
    (publication_arithmetic_reconstructs normal candidate)

/-- Compose the author-approved support split without invoking the old package. -/
theorem publication_complete_statistics_scope.{u,v,w}
    (normal : RootedNormalFormSpecification) (candidate : PublicationArithmetic)
    (fuel : RecurrenceFuelLaws) (support : LegacyDPStatisticsSpecification.{u,v,w}) :
    CoordinateStatisticsSpecification.{u,v,w} :=
  complete_core_scope_iff.mpr
    ⟨⟨publication_arithmetic_original_contract normal candidate, fuel⟩, support⟩

#print axioms publication_arithmetic_reconstructs
#print axioms publication_arithmetic_original_contract
#print axioms publication_complete_statistics_scope
end ReducibleFlow.Statement

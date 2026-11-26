module
public import RebalancedRootedSolution
public import RebalancedStructureSolution
public import PublicationArithmeticSolution
public import PublicationArithmeticReconstruction

/-! Whole-subject reconstruction for the three linked entries.
The author-approved supporting groups are explicit arguments, not omitted
claims or assumptions of an independent registry Challenge. -/
@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

structure FinalPublicationScope : Prop where
  rooted : RootedEnumerationSpecification
  structureAndEveryRoot : CardinalStructureSpecification
  statisticsAndElections : CoordinateStatisticsSpecification.{u,v,w}
  selfcores : SelfcoreFamilySpecification
  flatStrong : FlatStrongNumberOutput flatStrongNumber

theorem final_publication_scope_from_interfaces
    (rooted : RootedEnumerationSpecification) (normal : RootedNormalFormSpecification)
    (structural : PublicationStructureSpecification) (selfcores : SelfcoreFamilySpecification)
    (flatStrong : FlatStrongNumberOutput flatStrongNumber)
    (arithmetic : PublicationArithmetic) (structuralSupport : StructuralSupportingSpecification)
    (fuel : RecurrenceFuelLaws) (legacySupport : LegacyDPStatisticsSpecification.{u,v,w}) :
    FinalPublicationScope.{u,v,w} := by
  exact {
    rooted := rooted
    structureAndEveryRoot := publication_structure_scope_iff.mpr ⟨structural, structuralSupport⟩
    statisticsAndElections := publication_complete_statistics_scope normal arithmetic fuel legacySupport
    selfcores := selfcores
    flatStrong := flatStrong
  }

theorem final_publication_scope : FinalPublicationScope.{u,v,w} :=
  final_publication_scope_from_interfaces rooted_enumeration_package rooted_normal_form_package
    publication_structure_package selfcore_family_package flat_strong_family_package publicationArithmetic
    structural_supporting_package recurrence_fuel_laws legacy_dp_statistics_package

#print axioms final_publication_scope_from_interfaces
#print axioms final_publication_scope
end ReducibleFlow.Statement

module
public import RootedEnumerationEntry
public import CardinalStructurePackages
public import NormalizedStatisticsPackages

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

/-- The three complete mathematical subjects in one proposition. This is
the one-entry size experiment, not a claim that a registry cap is met.
The scalar normalizations preserve every original subject clause by iff;
the 74 original proof obligations and PROGRAM ports remain unchanged. -/
structure CompletePrincipalSpecification : Prop where
  rooted : RootedEnumerationSpecification
  structureAndEveryRoot : CardinalStructureSpecification
  statisticsAndElections : NormalizedStatisticsSpecification.{u,v,w}

theorem complete_principal_package : CompletePrincipalSpecification.{u,v,w} :=
  ⟨rooted_enumeration_package, cardinal_structure_package,
    normalized_statistics_package⟩

end ReducibleFlow.Statement

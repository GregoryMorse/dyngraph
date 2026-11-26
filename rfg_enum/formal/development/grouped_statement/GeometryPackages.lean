module
public import GeometryModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem geometry_package : GeometrySpecification := by
  constructor
  · intro n E loopless strong
    exact unpointed_contraction_theorem (finListing n) E loopless strong
  · intro n E h flow
    exact hierarchy_characterization (finListing n).elements (finListing n).complete flow
  · intro n E h flow reducible
    exact canonical_assembly_exists (finListing n).elements (finListing n).complete flow reducible
  · intro n E h I label header assembly
    exact ⟨assembly_reducible (finListing n).elements (finListing n).complete assembly,
      fun _ _ => assembly_scc_iff assembly⟩
  · intro n E h I J label header other otherHeader first second
    exact ⟨fun _ _ => assembly_partition_unique first second,fun _ => assembly_headers_unique first second⟩
  · intro n E F h subset flow reducible
    exact reducible_under_deletion (finListing n).elements (finListing n).complete subset flow reducible
  · intro n E h a b flow reducible dominates
    exact reducible_backedge_insertion (finListing n).elements (finListing n).complete flow reducible dominates
  · intro n E h strong reducible
    exact return_composition_iff (finListing n).elements (finListing n).complete strong reducible
  · intro n E S root e outside strong allRoots hierarchy descent proper
    exact descendant_unique_exit (finListing n).elements (finListing n).complete strong allRoots hierarchy descent proper
  · intro n E S b x h entry strong blockStrong outside escape
    exact peel_reducible_iff (finListing n).elements (finListing n).complete entry strong blockStrong outside escape
  · intro n E h Q f onto fibers flow reducible
    exact quotient_reducible (finListing n).elements (finListing n).complete onto fibers flow reducible
  · intro n E S h b entry outside flow inner outer
    exact common_entry_unquotient_reducible (finListing n).elements (finListing n).complete entry outside flow inner outer
  · intro n E h strong flat
    exact flat_sem_iff (finListing n).elements (finListing n).complete strong flat
  · intro n E r allRoots surviving
    exact return_deletion_everywhere (finListing n).elements (finListing n).complete allRoots surviving
  · intro n E x u v strong deleted ux vx uv first second
    exact unique_return_irreducible (finListing n).elements (finListing n).complete strong deleted ux vx uv first second
  · intro n E
    simpa only [ElectionModeValid,SourceElectionModeValid] using
      election_mode_component_iff (finListing n) .some E
  · intro n E
    simpa only [ElectionModeValid,SourceElectionModeValid] using
      election_mode_component_iff (finListing n) .every E

#print axioms geometry_package
end ReducibleFlow.Statement

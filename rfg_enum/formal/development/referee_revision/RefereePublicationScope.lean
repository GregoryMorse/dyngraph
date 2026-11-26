module
public import RefereeRootedSolution
public import RefereeStructureSolution
public import RefereeArithmeticSolution
public import FinalPublicationScope

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
universe u v w

def referee_arithmetic_record : PublicationArithmetic where
  arithmeticPrefix := arithmeticData
  claim_someComponents := publication_some_components
  claim_everyComponents := publication_every_components
  claim_moments_binomial := publication_moments_binomial
  claim_moments_inversion := publication_moments_inversion
  claim_moments_noSingleHeader := publication_moments_no_single_header
  claim_moments_singletonClassEmpty := publication_moments_singleton_class_empty
  claim_moments_somewhereCount := publication_moments_somewhere_count
  claim_moments_oneRoot := publication_moments_one_root
  claim_moments_allRoots := publication_moments_all_roots
  claim_moments_everywhereClass := publication_moments_everywhere_class
  claim_moments_total := publication_moments_total
  claim_labeledElections := publication_labeled_elections
  claim_massRecurrence_recurrence := publication_mass_recurrence
  claim_massRecurrence_decreases := publication_mass_recurrence_decreases
  claim_massRecurrence_singleton := publication_mass_recurrence_singleton
  claim_massRecurrence_unit := publication_mass_recurrence_unit
  claim_gamma_recurrence := publication_gamma_recurrence
  claim_gamma_decreases := publication_gamma_decreases
  claim_determinant := publication_determinant
  claim_producers_gamma := publication_producers_gamma
  claim_producers_primitive := publication_producers_primitive
  claim_producers_fixed := publication_producers_fixed
  claim_producers_classes := publication_producers_classes
  claim_massKernel_above := publication_mass_kernel_above
  claim_massKernel_singleton := publication_mass_kernel_singleton
  claim_massUnit := publication_mass_unit
  claim_terminalStructure_structureTheorem := publication_terminal_fan_structure
  claim_terminalStructure_count := publication_terminal_fan_count
  claim_terminalFans_recurrence := publication_terminal_fans_recurrence
  claim_terminalFans_decreases := publication_terminal_fans_decreases
  claim_terminalFans_total := publication_terminal_fans_total
  claim_twoAllLabels := publication_two_all_labels
  claim_twoSecondMoment := publication_two_second_moment
  claim_twoRootRecurrence_recurrence := publication_two_root_recurrence
  claim_standard_gamma_block_determinant := publication_gamma_matrix_tree_determinant
  claim_gamma_partition_word_length := publication_gamma_partition_word_length
  claim_gamma_partition_word_strictly_shorter := publication_gamma_partition_word_strictly_shorter
  claim_gamma_unit_census := publication_gamma_unit_census
  claim_gamma_empty_census := publication_gamma_empty_census
  claim_gamma_singleton_census := publication_gamma_singleton_census

theorem referee_full_publication_scope : FinalPublicationScope.{u,v,w} :=
  final_publication_scope_from_interfaces
    ⟨rooted_identities, ⟨rooted_labeled_counts, rooted_exit_counts⟩, rooted_unlabeled_counts⟩
    ⟨rooted_normal_form⟩
    ⟨every_root_geometry, single_entry_and_reversal, sharp_edge_bound,
      every_root_species, unique_entry_species, support_structure,
      rooted_cycle_index, unpointed_cycle_index⟩
    selfcore_family_package flat_strong_family_package referee_arithmetic_record
    structural_supporting_package recurrence_fuel_laws legacy_dp_statistics_package

#print axioms referee_full_publication_scope
end ReducibleFlow.Statement

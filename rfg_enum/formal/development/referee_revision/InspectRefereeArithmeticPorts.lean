module
public meta import SpecifiedValueStatementAudit
public meta import InspectRefereeArithmeticKernelTypes
import all RefereeArithmeticBinding
import all PublicationArithmeticModels
set_option maxHeartbeats 2000000
public meta section
open Lean Meta Elab Command

elab "#audit_referee_ports" : command => do
  let roots : Array Name := #[
    ``ReducibleFlow.Statement.arithmetic_data_unique,
    ``ReducibleFlow.Statement.publication_some_components,
    ``ReducibleFlow.Statement.publication_every_components,
    ``ReducibleFlow.Statement.publication_moments_binomial,
    ``ReducibleFlow.Statement.publication_moments_inversion,
    ``ReducibleFlow.Statement.publication_moments_no_single_header,
    ``ReducibleFlow.Statement.publication_moments_singleton_class_empty,
    ``ReducibleFlow.Statement.publication_moments_somewhere_count,
    ``ReducibleFlow.Statement.publication_moments_one_root,
    ``ReducibleFlow.Statement.publication_moments_all_roots,
    ``ReducibleFlow.Statement.publication_moments_everywhere_class,
    ``ReducibleFlow.Statement.publication_moments_total,
    ``ReducibleFlow.Statement.publication_labeled_elections,
    ``ReducibleFlow.Statement.publication_mass_recurrence,
    ``ReducibleFlow.Statement.publication_mass_recurrence_decreases,
    ``ReducibleFlow.Statement.publication_mass_recurrence_singleton,
    ``ReducibleFlow.Statement.publication_mass_recurrence_unit,
    ``ReducibleFlow.Statement.publication_gamma_recurrence,
    ``ReducibleFlow.Statement.publication_gamma_decreases,
    ``ReducibleFlow.Statement.publication_determinant,
    ``ReducibleFlow.Statement.publication_producers_gamma,
    ``ReducibleFlow.Statement.publication_producers_primitive,
    ``ReducibleFlow.Statement.publication_producers_fixed,
    ``ReducibleFlow.Statement.publication_producers_classes,
    ``ReducibleFlow.Statement.publication_mass_unit,
    ``ReducibleFlow.Statement.publication_terminal_fan_structure,
    ``ReducibleFlow.Statement.publication_terminal_fan_count,
    ``ReducibleFlow.Statement.publication_terminal_fans_recurrence,
    ``ReducibleFlow.Statement.publication_terminal_fans_decreases,
    ``ReducibleFlow.Statement.publication_terminal_fans_total,
    ``ReducibleFlow.Statement.publication_two_all_labels,
    ``ReducibleFlow.Statement.publication_two_second_moment,
    ``ReducibleFlow.Statement.publication_two_root_recurrence,
    ``ReducibleFlow.Statement.publication_gamma_matrix_tree_determinant,
    ``ReducibleFlow.Statement.publication_gamma_unit_census,
    ``ReducibleFlow.Statement.arithmetic_carrier_package]
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Formal.finListing, ``ReducibleFlow.Statement.FinListingOutput,
      ``ReducibleFlow.Statement.fin_listing_output_native, ``ReducibleFlow.Statement.fin_listing_output_unique⟩,
    ⟨``ReducibleFlow.Formal.permutationOrbitSetoid, ``ReducibleFlow.Statement.OrbitSetoidOutput,
      ``ReducibleFlow.Statement.orbit_setoid_output_native, ``ReducibleFlow.Statement.orbit_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.sigmaListing, ``ReducibleFlow.Statement.SigmaListingOutput,
      ``ReducibleFlow.Statement.sigma_listing_output_native, ``ReducibleFlow.Statement.sigma_listing_output_unique⟩,
    ⟨``ReducibleFlow.Formal.sccSetoid, ``ReducibleFlow.Statement.SCCSetoidOutput,
      ``ReducibleFlow.Statement.scc_setoid_output_native, ``ReducibleFlow.Statement.scc_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.graphFamilyPlainSetoid, ``ReducibleFlow.Statement.PlainFamilySetoidOutput,
      ``ReducibleFlow.Statement.plain_family_setoid_output_native, ``ReducibleFlow.Statement.plain_family_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.Factorial, ``ReducibleFlow.Statement.FactorialProgramOutput,
      ``ReducibleFlow.Statement.factorial_program_output_native, ``ReducibleFlow.Statement.factorial_program_output_unique⟩,
    ⟨``ReducibleFlow.Formal.ElectionModeValid, ``ReducibleFlow.Statement.ModeSelectorOutput,
      ``ReducibleFlow.Statement.mode_selector_output_native, ``ReducibleFlow.Statement.mode_selector_output_unique⟩,
    ⟨``ReducibleFlow.Formal.cyclicPermutation, ``ReducibleFlow.Statement.CyclicPermutationOutput,
      ``ReducibleFlow.Statement.cyclic_permutation_output_native, ``ReducibleFlow.Statement.cyclic_permutation_output_unique⟩,
    ⟨``ReducibleFlow.Statement.arithmeticData, ``ReducibleFlow.Statement.RefereeArithmeticDataOutput,
      ``ReducibleFlow.Statement.referee_arithmetic_data_native, ``ReducibleFlow.Statement.referee_arithmetic_data_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)
  IO.FS.writeFile "referee_arithmetic_ports.json" report.pretty

#audit_referee_ports

module
public meta import SpecifiedValueStatementAudit
import all RefereeStructureSolution
import all RefereePublicationScope
set_option maxHeartbeats 2000000
public meta section
open Lean Meta Elab Command

elab "#audit_referee_ports" : command => do
  let roots : Array Name := #[
    ``ReducibleFlow.Statement.every_root_geometry,
    ``ReducibleFlow.Statement.single_entry_and_reversal,
    ``ReducibleFlow.Statement.sharp_edge_bound,
    ``ReducibleFlow.Statement.every_root_species,
    ``ReducibleFlow.Statement.unique_entry_species,
    ``ReducibleFlow.Statement.support_structure,
    ``ReducibleFlow.Statement.rooted_cycle_index,
    ``ReducibleFlow.Statement.unpointed_cycle_index,
    ``ReducibleFlow.Statement.structural_data_package,
    ``ReducibleFlow.Statement.flat_strong_family_package,
    ``ReducibleFlow.Statement.selfcore_family_package,
    ``ReducibleFlow.Statement.selfcore_output_native,
    ``ReducibleFlow.Statement.selfcore_output_unique,
    ``ReducibleFlow.Statement.referee_full_publication_scope]
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Formal.finListing, ``ReducibleFlow.Statement.FinListingOutput,
      ``ReducibleFlow.Statement.fin_listing_output_native, ``ReducibleFlow.Statement.fin_listing_output_unique⟩,
    ⟨``ReducibleFlow.Formal.permutationOrbitSetoid, ``ReducibleFlow.Statement.OrbitSetoidOutput,
      ``ReducibleFlow.Statement.orbit_setoid_output_native, ``ReducibleFlow.Statement.orbit_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.protectedOptionLabels, ``ReducibleFlow.Statement.OptionLabelsOutput,
      ``ReducibleFlow.Statement.option_labels_output_native, ``ReducibleFlow.Statement.option_labels_output_unique⟩,
    ⟨``ReducibleFlow.Formal.rootedFamilySetoid, ``ReducibleFlow.Statement.RootedSetoidOutput,
      ``ReducibleFlow.Statement.rooted_setoid_output_native, ``ReducibleFlow.Statement.rooted_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.sccSetoid, ``ReducibleFlow.Statement.SCCSetoidOutput,
      ``ReducibleFlow.Statement.scc_setoid_output_native, ``ReducibleFlow.Statement.scc_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.sigmaListing, ``ReducibleFlow.Statement.SigmaListingOutput,
      ``ReducibleFlow.Statement.sigma_listing_output_native, ``ReducibleFlow.Statement.sigma_listing_output_unique⟩,
    ⟨``ReducibleFlow.Statement.barePoleAction, ``ReducibleFlow.Statement.PoleLabelsOutput,
      ``ReducibleFlow.Statement.pole_labels_output_native, ``ReducibleFlow.Statement.pole_labels_output_unique⟩,
    ⟨``ReducibleFlow.Statement.ueeSetoid, ``ReducibleFlow.Statement.UEESetoidOutput,
      ``ReducibleFlow.Statement.uee_setoid_output_native, ``ReducibleFlow.Statement.uee_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Statement.flatStrongNumber, ``ReducibleFlow.Statement.FlatStrongProgramOutput,
      ``ReducibleFlow.Statement.flat_strong_program_output_native, ``ReducibleFlow.Statement.flat_strong_program_output_unique⟩,
    ⟨``ReducibleFlow.Statement.sShift, ``ReducibleFlow.Statement.SeriesShiftOutput,
      ``ReducibleFlow.Statement.series_shift_output_native, ``ReducibleFlow.Statement.series_shift_output_unique⟩,
    ⟨``ReducibleFlow.Statement.sPower, ``ReducibleFlow.Statement.SeriesPowerOutput,
      ``ReducibleFlow.Statement.series_power_output_native, ``ReducibleFlow.Statement.series_power_output_unique⟩,
    ⟨``ReducibleFlow.Statement.sExp, ``ReducibleFlow.Statement.SeriesExpOutput,
      ``ReducibleFlow.Statement.series_exp_output_native, ``ReducibleFlow.Statement.series_exp_output_unique⟩,
    ⟨``ReducibleFlow.Statement.sQuotient, ``ReducibleFlow.Statement.SeriesQuotientOutput,
      ``ReducibleFlow.Statement.series_quotient_output_native, ``ReducibleFlow.Statement.series_quotient_output_unique⟩,
    ⟨``ReducibleFlow.Statement.sLog, ``ReducibleFlow.Statement.SeriesLogOutput,
      ``ReducibleFlow.Statement.series_log_output_native, ``ReducibleFlow.Statement.series_log_output_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)
  IO.FS.writeFile "referee_structure_ports.json" report.pretty

#audit_referee_ports

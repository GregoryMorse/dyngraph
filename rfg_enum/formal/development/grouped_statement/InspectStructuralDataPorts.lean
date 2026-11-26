module
public meta import SpecifiedValueStatementAudit
public meta import DeclarationBinderAudit
import all StructuralDataPackages
set_option maxHeartbeats 0

public meta section
open Lean Meta Elab Command

elab "#audit_structural_data_ports" : command => do
  let roots : Array Name := #[
    ``ReducibleFlow.Statement.publication_structure_package,
    ``ReducibleFlow.Statement.structural_data_package,
    ``ReducibleFlow.Statement.bareBlockTerms,
    ``ReducibleFlow.Statement.bareCompleteBlock]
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
      ``ReducibleFlow.Statement.uee_setoid_output_native, ``ReducibleFlow.Statement.uee_setoid_output_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)
  IO.FS.writeFile "structural_data_ports.json" report.pretty
  logInfo "Eight independent structural-data specifications and complete uniqueness checked."

#audit_structural_data_ports

#audit_proof_erased [
  ReducibleFlow.Statement.structural_data_constraints_iff
] to "structural_data_constraints.json"

#audit_declaration_binders [
  ReducibleFlow.Statement.StructuralDataSpecification,
  ReducibleFlow.Statement.structural_data_package
] to "structural_data_binders.json"

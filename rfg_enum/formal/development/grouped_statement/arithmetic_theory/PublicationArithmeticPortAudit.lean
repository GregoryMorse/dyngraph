module
public meta import SpecifiedValueStatementAudit
import all PublicationArithmeticCertificate
import all ArithmeticCarrierPackages

/-! The full record type contains every pointwise equation and principal
assertion. Its output criterion refers only to that independent type: every
inhabitant must be this same value. The native implementation is not used
in the criterion. Both inhabitation and full-value uniqueness are proved.
-/
set_option maxHeartbeats 2000000
public meta section
open Lean Meta Elab Command

elab "#audit_arithmetic_ports" : command => do
  let roots := #[``ReducibleFlow.Statement.publication_arithmetic_reconstructs,
    ``ReducibleFlow.Statement.publication_arithmetic_original_contract,
    ``ReducibleFlow.Statement.arithmetic_carrier_package]
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Statement.publicationArithmetic, ``ReducibleFlow.Statement.ArithmeticRecordOutput,
      ``ReducibleFlow.Statement.arithmetic_record_output_native, ``ReducibleFlow.Statement.arithmetic_record_output_unique⟩,
    ⟨``ReducibleFlow.Formal.finListing, ``ReducibleFlow.Statement.FinListingOutput,
      ``ReducibleFlow.Statement.fin_listing_output_native, ``ReducibleFlow.Statement.fin_listing_output_unique⟩,
    ⟨``ReducibleFlow.Formal.permutationOrbitSetoid, ``ReducibleFlow.Statement.OrbitSetoidOutput,
      ``ReducibleFlow.Statement.orbit_setoid_output_native, ``ReducibleFlow.Statement.orbit_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.sccSetoid, ``ReducibleFlow.Statement.SCCSetoidOutput,
      ``ReducibleFlow.Statement.scc_setoid_output_native, ``ReducibleFlow.Statement.scc_setoid_output_unique⟩,
    ⟨``ReducibleFlow.Formal.sigmaListing, ``ReducibleFlow.Statement.SigmaListingOutput,
      ``ReducibleFlow.Statement.sigma_listing_output_native, ``ReducibleFlow.Statement.sigma_listing_output_unique⟩,
    ⟨``ReducibleFlow.Formal.graphFamilyPlainSetoid, ``ReducibleFlow.Statement.PlainFamilySetoidOutput,
      ``ReducibleFlow.Statement.plain_family_setoid_output_native, ``ReducibleFlow.Statement.plain_family_setoid_output_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots roots bindings)
  IO.FS.writeFile "arithmetic_record_port.json" report.pretty

#audit_arithmetic_ports

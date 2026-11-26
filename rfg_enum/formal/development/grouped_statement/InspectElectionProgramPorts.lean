module
public meta import SpecifiedValueStatementAudit
import all ElectionProgramPorts
set_option maxHeartbeats 0

public meta section
open Lean Meta Elab Command

elab "#audit_election_program_ports" : command => do
  let bindings : Array SpecifiedValueBinding := #[
    ⟨``ReducibleFlow.Statement.electionSCCPrograms,
      ``ReducibleFlow.Statement.SCCProgramEquations,
      ``ReducibleFlow.Statement.scc_program_equations_native,
      ``ReducibleFlow.Statement.scc_program_equations_unique⟩,
    ⟨``ReducibleFlow.Statement.gammaCompiler,
      ``ReducibleFlow.Statement.GammaProgramEquation,
      ``ReducibleFlow.Statement.gamma_program_equation_native,
      ``ReducibleFlow.Statement.gamma_program_equation_unique⟩]
  let report ← liftTermElabM (auditSpecifiedStatementRoots
    #[``ReducibleFlow.Statement.scc_program_equations_reject_zero] bindings)
  IO.FS.writeFile "election_program_ports.json" report.pretty

#audit_election_program_ports

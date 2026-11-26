module
public meta import ProofErasedStatementAudit
import all PublicationStructurePackages
set_option maxHeartbeats 0

#audit_proof_erased [
  ReducibleFlow.Statement.publication_structure_package,
  ReducibleFlow.Statement.bareBlockTerms,
  ReducibleFlow.Statement.bareCompleteBlock
] to "publication_structure_dependencies.json"

#audit_proof_erased [
  ReducibleFlow.Statement.publication_structure_scope_iff,
  ReducibleFlow.Statement.structural_supporting_package
] to "structural_supporting_scope.json"

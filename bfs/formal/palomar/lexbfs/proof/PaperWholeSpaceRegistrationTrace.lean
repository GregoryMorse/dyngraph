module
public import PaperWholeSpaceRegistration

@[expose] public section

/-! D4 / LEX:extra:registration and complexity:certificate_space.
Observe the actual isolated-registration guard, heap fork and returned
state. A registration at an existing cell does not allocate a node. -/
namespace DynamicLexBFS.PaperWholeSpaceRegistrationTrace
open History CertificateHeap PaperCertificatePeakProgram

def machine (state : PaperStoredRegistration.State Nat) : LeafMachine.State Nat :=
  state.base.base.base.core.machine

def registerPoints (state : LeafMachine.State Nat) (tip : Nat) : List Snapshot :=
  match state.base.certificate.heap tip with
  | some ⟨_, _, .done v time⟩ =>
    fork state.base.certificate tip .root 0 (.done v time) (.cell state.base.nextSlot)
  | _ => [observe state.base.certificate]

def ensurePoints (state : PaperStoredRegistration.State Nat) (v : Nat) : List Snapshot :=
  if PaperEndpointRegistration.tracked (machine state) v then [observe (machine state).base.certificate]
  else registerPoints (machine state) state.tip

def points : PaperStoredRegistration.State Nat → List Nat → List Snapshot
  | state, [] => [observe (machine state).base.certificate]
  | state, v::rest =>
    ensurePoints state v ++ points (PaperEndpointRegistration.ensure state v).1 rest

end DynamicLexBFS.PaperWholeSpaceRegistrationTrace

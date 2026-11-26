module
public import WordHashCommonBackendOwnedEraseGuards

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDualGuard
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def missing {dataWidth : Nat} (physical : WordHashPhysicalControl.State dataWidth) : Bool :=
  decide ((WordHashPhysicalControl.returnedPacket physical.core).answerTag.val=0)

def run (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedEraseGuards.guard dataWidth (.register (.packet true .answerTag)) (.literal 0) .equal state

theorem run_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth state).1.1.current.control physical ∧
    Cache dataWidth (run dataWidth state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth state).1.1 input ∧ (run dataWidth state).1.2=missing physical ∧
    (run dataWidth state).2≤15 := by
  have hp:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost dataWidth
    (.register (.packet true .answerTag)) (.literal 0) .equal state input physical h cache owned
  exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2⟩

theorem run_ready (dataWidth : Nat) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth state).1.1 :=
  WordHashCommonBackendOwnedEraseGuards.guard_ready dataWidth
    (.register (.packet true .answerTag)) (.literal 0) .equal state ready

end DynamicLexBFS.WordHashCommonBackendOwnedDualGuard

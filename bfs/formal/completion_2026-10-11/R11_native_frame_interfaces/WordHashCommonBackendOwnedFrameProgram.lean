import WordHashCommonBackendOwnedFrameInput
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrame
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedFrameInput (Action plan context code caller callInput)

attribute [local irreducible] WordHashCommonBackendMachine.execute WordHashCommonBackendIngress.profile

def reference {dataWidth : Nat} (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=(WordHashPhysicalFrame.raw (context action physical) (code action) input.frame physical.core).core}

def finish (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) : State dataWidth×Nat :=
  let entered:=WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
  let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (caller action))) entered.1.backend
  let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 ({entered.1 with backend:=changed.1},changed.2)
  (adapted.1,prepared.2+entered.2+adapted.2)

def bound : Nat := 174+114+WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (action : Action) (state : State dataWidth) : State dataWidth×Nat :=
  finish dataWidth action (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state)

theorem finish_backend (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.current.control.bank.bank.backend=
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend).1 := rfl

theorem finish_counters (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.current.control.counters=prepared.1.current.control.counters := rfl

theorem finish_owned (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.owned=prepared.1.owned := rfl

theorem finish_limit (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.current.limit=prepared.1.current.limit := rfl

theorem finish_count (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).2=prepared.2+
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).2+
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend).2 := rfl

end DynamicLexBFS.WordHashCommonBackendOwnedFrame

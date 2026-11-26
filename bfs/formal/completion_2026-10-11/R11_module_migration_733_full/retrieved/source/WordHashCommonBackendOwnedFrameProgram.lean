module
public import WordHashCommonBackendOwnedFrameInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrame
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedFrameInput (Action plan context code caller callInput)

attribute [local irreducible] WordHashCommonBackendMachine.execute WordHashCommonBackendIngress.profile

def join {cfg : WordHashCommonLayout.Layout}
    (prepared : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (entered : WordHashCommonBackendIngress.CoreState cfg×Nat)
    (changed : WordHashCommonBackendMachine.CoreState cfg×Nat) : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat :=
  let current : WordHashCommonBackendControlLimit.CoreState cfg :=
    ⟨⟨⟨{entered.1 with backend:=changed.1},prepared.1.current.control.bank.depth⟩,
      prepared.1.current.control.counters⟩,prepared.1.current.limit⟩
  (⟨current,prepared.1.owned⟩,prepared.2+entered.2+changed.2)

def reference {dataWidth : Nat} (action : Action) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=(WordHashPhysicalFrame.raw (context action physical) (code action) input.frame physical.core).core}

def finish (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) : State dataWidth×Nat :=
  let entered:=WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
  let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (caller action))) entered.1.backend
  join prepared entered changed

def bound : Nat := 174+114+WordHashCommonROMNativeCall.allowance

def run (dataWidth : Nat) (action : Action) (state : State dataWidth) : State dataWidth×Nat :=
  finish dataWidth action (WordHashCommonBackendOwnedInput.produce dataWidth (plan action) state)

theorem join_backend {cfg : WordHashCommonLayout.Layout}
    (prepared : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (entered : WordHashCommonBackendIngress.CoreState cfg×Nat)
    (changed : WordHashCommonBackendMachine.CoreState cfg×Nat) :
    (join prepared entered changed).1.current.control.bank.bank.backend=changed.1 := rfl

theorem join_counters {cfg : WordHashCommonLayout.Layout}
    (prepared : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (entered : WordHashCommonBackendIngress.CoreState cfg×Nat)
    (changed : WordHashCommonBackendMachine.CoreState cfg×Nat) :
    (join prepared entered changed).1.current.control.counters=prepared.1.current.control.counters := rfl

theorem join_owned {cfg : WordHashCommonLayout.Layout}
    (prepared : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (entered : WordHashCommonBackendIngress.CoreState cfg×Nat)
    (changed : WordHashCommonBackendMachine.CoreState cfg×Nat) :
    (join prepared entered changed).1.owned=prepared.1.owned := rfl

theorem join_limit {cfg : WordHashCommonLayout.Layout}
    (prepared : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (entered : WordHashCommonBackendIngress.CoreState cfg×Nat)
    (changed : WordHashCommonBackendMachine.CoreState cfg×Nat) :
    (join prepared entered changed).1.current.limit=prepared.1.current.limit := rfl

theorem join_count {cfg : WordHashCommonLayout.Layout}
    (prepared : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (entered : WordHashCommonBackendIngress.CoreState cfg×Nat)
    (changed : WordHashCommonBackendMachine.CoreState cfg×Nat) :
    (join prepared entered changed).2=prepared.2+entered.2+changed.2 := rfl

theorem join_eq_ingress (dataWidth : Nat) (prepared : State dataWidth×Nat)
    (entered : WordHashCommonBackendIngress.State dataWidth×Nat)
    (changed : WordHashCommonBackendMachine.State dataWidth×Nat) :
    join prepared entered changed=
      let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 ({entered.1 with backend:=changed.1},changed.2)
      (adapted.1,prepared.2+entered.2+adapted.2) := rfl

theorem finish_eq_join (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    finish dataWidth action prepared=join prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend) := rfl

theorem finish_eq_previous (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    finish dataWidth action prepared=
      let entered:=WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank
      let changed:=WordHashCommonBackendMachine.execute (.callback (.caller (caller action))) entered.1.backend
      let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 ({entered.1 with backend:=changed.1},changed.2)
      (adapted.1,prepared.2+entered.2+adapted.2) :=
  (finish_eq_join dataWidth action prepared).trans
    (join_eq_ingress dataWidth prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend))

theorem finish_backend (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.current.control.bank.bank.backend=
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend).1 :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.current.control.bank.bank.backend) (finish_eq_join dataWidth action prepared)).trans
    (join_backend prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend))

theorem finish_counters (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.current.control.counters=prepared.1.current.control.counters :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.current.control.counters) (finish_eq_join dataWidth action prepared)).trans
    (join_counters prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend))

theorem finish_owned (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.owned=prepared.1.owned :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.owned) (finish_eq_join dataWidth action prepared)).trans
    (join_owned prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend))

theorem finish_limit (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).1.current.limit=prepared.1.current.limit :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.current.limit) (finish_eq_join dataWidth action prepared)).trans
    (join_limit prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend))

theorem finish_count (dataWidth : Nat) (action : Action) (prepared : State dataWidth×Nat) :
    (finish dataWidth action prepared).2=prepared.2+
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).2+
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend).2 :=
  (congrArg (fun result : State dataWidth×Nat=>result.2) (finish_eq_join dataWidth action prepared)).trans
    (join_count prepared
      (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank)
      (WordHashCommonBackendMachine.execute (.callback (.caller (caller action)))
        (WordHashCommonBackendIngress.profile dataWidth WordHashInteriorFrame.loadCode prepared.1.current.control.bank.bank).1.backend))

end DynamicLexBFS.WordHashCommonBackendOwnedFrame

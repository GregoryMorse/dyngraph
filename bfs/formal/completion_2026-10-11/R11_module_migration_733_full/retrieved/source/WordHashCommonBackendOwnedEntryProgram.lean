module
public import WordHashCommonBackendOwnedFrame
public import WordHashCommonBackendOwnedFrameCapture

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedNormalizeEntry
open WordHashCommonBackendOwnedCaller (State)

attribute [local irreducible] WordHashCommonBackendOwnedCaller.boot
  WordHashCommonBackendOwnedFrame.run WordHashCommonBackendOwnedFrameCapture.run
  WordHashCommonBackendControlInit.boot

def join {cfg : WordHashCommonLayout.Layout}
    (entered normalized captured : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (initialized : WordHashCommonBackendControlState.CoreState cfg×Nat) :
    WordHashCommonBackendOwnedCaller.CoreState cfg×Nat :=
  (⟨⟨initialized.1,captured.1.current.limit⟩,captured.1.owned⟩,
    entered.2+normalized.2+captured.2+initialized.2)

theorem join_control {cfg : WordHashCommonLayout.Layout}
    (entered normalized captured : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (initialized : WordHashCommonBackendControlState.CoreState cfg×Nat) :
    (join entered normalized captured initialized).1.current.control=initialized.1 := rfl

theorem join_backend {cfg : WordHashCommonLayout.Layout}
    (entered normalized captured : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (initialized : WordHashCommonBackendControlState.CoreState cfg×Nat) :
    (join entered normalized captured initialized).1.current.control.bank.bank.backend=initialized.1.bank.bank.backend := rfl

theorem join_owned {cfg : WordHashCommonLayout.Layout}
    (entered normalized captured : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (initialized : WordHashCommonBackendControlState.CoreState cfg×Nat) :
    (join entered normalized captured initialized).1.owned=captured.1.owned := rfl

theorem join_limit {cfg : WordHashCommonLayout.Layout}
    (entered normalized captured : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (initialized : WordHashCommonBackendControlState.CoreState cfg×Nat) :
    (join entered normalized captured initialized).1.current.limit=captured.1.current.limit := rfl

theorem join_count {cfg : WordHashCommonLayout.Layout}
    (entered normalized captured : WordHashCommonBackendOwnedCaller.CoreState cfg×Nat)
    (initialized : WordHashCommonBackendControlState.CoreState cfg×Nat) :
    (join entered normalized captured initialized).2=entered.2+normalized.2+captured.2+initialized.2 := rfl

theorem join_eq_previous (dataWidth : Nat) (entered normalized captured : State dataWidth×Nat)
    (initialized : WordHashCommonBackendControlState.State dataWidth×Nat) :
    join entered normalized captured initialized=
      let adapted:=WordHashCommonBackendOwnedCaller.withControl dataWidth captured.1 initialized
      (adapted.1,entered.2+normalized.2+captured.2+adapted.2) := rfl

def reference {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) :
    WordHashPhysicalFrame.Outcome dataWidth :=
  WordHashPhysicalFrame.normalize (WordHashCommonBackendIncomingBuild.input physical).frame physical

def outputInput {dataWidth : Nat} (physical : WordHashPhysicalStack.State dataWidth) : WordHashCallerIngress.Input dataWidth :=
  WordHashCommonBackendOwnedFrameCapture.output (WordHashCommonBackendIncomingBuild.input physical) (reference physical).core

def entered (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedCaller.boot dataWidth state

def normalized (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedFrame.run dataWidth .normalize (entered dataWidth state).1

def captured (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  WordHashCommonBackendOwnedFrameCapture.run dataWidth (normalized dataWidth state).1

def initialized (dataWidth : Nat) (state : State dataWidth) : WordHashCommonBackendControlState.State dataWidth×Nat :=
  WordHashCommonBackendControlInit.boot dataWidth (captured dataWidth state).1.current.control

def run (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  let first:=WordHashCommonBackendOwnedCaller.boot dataWidth state
  let second:=WordHashCommonBackendOwnedFrame.run dataWidth .normalize first.1
  let third:=WordHashCommonBackendOwnedFrameCapture.run dataWidth second.1
  let fourth:=WordHashCommonBackendControlInit.boot dataWidth third.1.current.control
  join first second third fourth

def bound : Nat := 233+WordHashCommonBackendOwnedFrame.bound+105+24

theorem run_eq_join (dataWidth : Nat) (state : State dataWidth) :
    run dataWidth state=join (entered dataWidth state) (normalized dataWidth state)
      (captured dataWidth state) (initialized dataWidth state) := rfl

theorem run_eq_previous (dataWidth : Nat) (state : State dataWidth) :
    run dataWidth state=
      let entered:=WordHashCommonBackendOwnedCaller.boot dataWidth state
      let normalized:=WordHashCommonBackendOwnedFrame.run dataWidth .normalize entered.1
      let captured:=WordHashCommonBackendOwnedFrameCapture.run dataWidth normalized.1
      let initialized:=WordHashCommonBackendOwnedCaller.withControl dataWidth captured.1
        (WordHashCommonBackendControlInit.boot dataWidth captured.1.current.control)
      (initialized.1,entered.2+normalized.2+captured.2+initialized.2) :=
  (run_eq_join dataWidth state).trans (join_eq_previous dataWidth
    (entered dataWidth state) (normalized dataWidth state) (captured dataWidth state) (initialized dataWidth state))

theorem run_control (dataWidth : Nat) (state : State dataWidth) :
    (run dataWidth state).1.current.control=(initialized dataWidth state).1 :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.current.control) (run_eq_join dataWidth state)).trans
    (join_control (entered dataWidth state) (normalized dataWidth state) (captured dataWidth state) (initialized dataWidth state))

theorem run_backend (dataWidth : Nat) (state : State dataWidth) :
    (run dataWidth state).1.current.control.bank.bank.backend=(initialized dataWidth state).1.bank.bank.backend :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.current.control.bank.bank.backend) (run_eq_join dataWidth state)).trans
    (join_backend (entered dataWidth state) (normalized dataWidth state) (captured dataWidth state) (initialized dataWidth state))

theorem run_owned (dataWidth : Nat) (state : State dataWidth) :
    (run dataWidth state).1.owned=(captured dataWidth state).1.owned :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.owned) (run_eq_join dataWidth state)).trans
    (join_owned (entered dataWidth state) (normalized dataWidth state) (captured dataWidth state) (initialized dataWidth state))

theorem run_limit (dataWidth : Nat) (state : State dataWidth) :
    (run dataWidth state).1.current.limit=(captured dataWidth state).1.current.limit :=
  (congrArg (fun result : State dataWidth×Nat=>result.1.current.limit) (run_eq_join dataWidth state)).trans
    (join_limit (entered dataWidth state) (normalized dataWidth state) (captured dataWidth state) (initialized dataWidth state))

theorem run_count (dataWidth : Nat) (state : State dataWidth) :
    (run dataWidth state).2=(entered dataWidth state).2+(normalized dataWidth state).2+
      (captured dataWidth state).2+(initialized dataWidth state).2 :=
  (congrArg (fun result : State dataWidth×Nat=>result.2) (run_eq_join dataWidth state)).trans
    (join_count (entered dataWidth state) (normalized dataWidth state) (captured dataWidth state) (initialized dataWidth state))

end DynamicLexBFS.WordHashCommonBackendOwnedNormalizeEntry

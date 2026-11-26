module
public import WordHashCommonBackendOwnedAccepted
public import WordHashCommonBackendOwnedRejected

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDispatch
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec addCharge)
open WordHashCallerIngress (Input)

def run (width : Nat) (base limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (next : Option (Frame width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) : (State width×Bool)×Nat :=
  addCharge 1 (match next with
    | none => WordHashCommonBackendOwnedRejected.run width state
    | some frame => WordHashCommonBackendOwnedAccepted.run width base limit frame scratch edit state ready hword)

def reference {width : Nat} (base limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (next : Option (Frame width)) (physical : WordHashPhysicalControl.State width) :=
  match next with
  | none => WordHashCommonBackendOwnedRejected.reference physical
  | some frame => WordHashCommonBackendOwnedAccepted.reference base limit frame scratch edit physical

def outputInput {width : Nat} (base limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (next : Option (Frame width)) (physical : WordHashPhysicalControl.State width) :=
  match next with
  | none => WordHashCommonBackendOwnedRejected.outputInput physical
  | some frame => WordHashCommonBackendOwnedAccepted.outputInput base limit frame scratch edit physical

def bound {width : Nat} (base limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (next : Option (Frame width)) (physical : WordHashPhysicalControl.State width) :=
  1+(match next with
    | none => WordHashCommonBackendOwnedRejected.bound
    | some frame => WordHashCommonBackendOwnedAccepted.charge base limit frame scratch edit physical)

theorem run_correct_cost (width : Nat) (base limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (next : Option (Frame width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Spec width (run width base limit scratch edit next state ready hword)
      (reference base limit scratch edit next physical) (outputInput base limit scratch edit next physical)
      (bound base limit scratch edit next physical) := by
  cases next with
  | none =>
    exact WordHashCommonBackendOwnedCoreResult.add_charge_correct width 1 1 _ _ _ _ (Nat.le_refl 1)
      (WordHashCommonBackendOwnedRejected.run_correct_cost width state input physical h cache owned)
  | some frame =>
    exact WordHashCommonBackendOwnedCoreResult.add_charge_correct width 1 1 _ _ _ _ (Nat.le_refl 1)
      (WordHashCommonBackendOwnedAccepted.run_correct_cost width base limit frame scratch edit state ready hword
        input physical h cache owned)

theorem run_ready (width : Nat) (base limit : Word width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (next : Option (Frame width))
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base limit scratch edit next state ready hword).1.1 := by
  cases next with
  | none => exact WordHashCommonBackendOwnedRejected.run_ready width state ready
  | some frame => exact WordHashCommonBackendOwnedAccepted.run_ready width base limit frame scratch edit state ready hword

end DynamicLexBFS.WordHashCommonBackendOwnedDispatch

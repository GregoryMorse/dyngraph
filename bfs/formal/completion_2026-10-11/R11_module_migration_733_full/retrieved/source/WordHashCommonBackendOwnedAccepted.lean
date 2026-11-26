module
public import WordHashCommonBackendOwnedEditArguments
public import WordHashCommonBackendOwnedProtectedFinish

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedAccepted
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendOwnedCoreResult (Spec)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedEditArguments (kind arguments)

def run (width : Nat) (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    (State width×Bool)×Nat :=
  WordHashCommonBackendOwnedProtectedFinish.run width base (kind edit) (arguments limit next scratch edit) state ready hword

def reference {width : Nat} (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedProtectedFinish.reference base (kind edit) (arguments limit next scratch edit) physical

def outputInput {width : Nat} (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedProtectedFinish.outputInput base (kind edit) (arguments limit next scratch edit) physical

def charge {width : Nat} (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalControl.State width) :=
  WordHashCommonBackendOwnedProtectedFinish.charge base (kind edit) (arguments limit next scratch edit) physical

theorem run_correct_cost (width : Nat) (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (state : State width) (ready : Ready width state) (hword : 7<2^width)
    (input : Input width) (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Spec width (run width base limit next scratch edit state ready hword) (reference base limit next scratch edit physical)
      (outputInput base limit next scratch edit physical) (charge base limit next scratch edit physical) :=
  WordHashCommonBackendOwnedProtectedFinish.run_correct_cost width base (kind edit)
    (arguments limit next scratch edit) state ready hword input physical h cache owned

theorem run_ready (width : Nat) (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width base limit next scratch edit state ready hword).1.1 :=
  WordHashCommonBackendOwnedProtectedFinish.run_ready width base (kind edit)
    (arguments limit next scratch edit) state ready hword

theorem charge_eq (width : Nat) (base limit : Word width) (next : Frame width) (scratch : Packet width)
    (edit : WordHashResizeMode.Edit width) (physical : WordHashPhysicalControl.State width) :
    charge base limit next scratch edit physical=13739+
      WordHashCommonBackendOwnedCoreCall.charge base (kind edit) (arguments limit next scratch edit)
        (WordHashCommonBackendOwnedProtectedCall.savedPhysical base physical)+WordHashCommonROMNativeCall.allowance :=
  WordHashCommonBackendOwnedProtectedFinish.charge_eq width base (kind edit) (arguments limit next scratch edit) physical

end DynamicLexBFS.WordHashCommonBackendOwnedAccepted

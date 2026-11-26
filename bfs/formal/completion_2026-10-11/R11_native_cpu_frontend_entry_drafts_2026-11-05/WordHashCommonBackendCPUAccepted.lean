module
public import WordHashCommonBackendCPUProtectedFinish
public import WordHashCommonBackendOwnedAccepted

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUAccepted
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)
open WordHashCommonBackendOwnedEditArguments (kind arguments)

def run (dataWidth : Nat) (base limit : Word dataWidth) (next : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUProtectedFinish.run dataWidth base (kind edit) (arguments limit next scratch edit) state valid hword

def charge (dataWidth : Nat) (base limit : Word dataWidth) (next : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Nat :=
  WordHashCommonBackendCPUProtectedFinish.charge dataWidth base (kind edit) (arguments limit next scratch edit) state valid hword

def bound (dataWidth : Nat) (base limit : Word dataWidth) (next : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUProtectedFinish.bound dataWidth base (kind edit) (arguments limit next scratch edit) physical

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (next : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Spec dataWidth (run dataWidth base limit next scratch edit state valid hword) (WordHashCommonBackendOwnedAccepted.reference base limit next scratch edit physical)
      (WordHashCommonBackendOwnedAccepted.outputInput base limit next scratch edit physical) ∧ charge dataWidth base limit next scratch edit state valid hword≤bound dataWidth base limit next scratch edit physical :=
  WordHashCommonBackendCPUProtectedFinish.correct_cost dataWidth base (kind edit) (arguments limit next scratch edit) state valid hword view saved physical bank control cache owned

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (next : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit next scratch edit state valid hword).1 :=
  WordHashCommonBackendCPUProtectedFinish.valid_after dataWidth base (kind edit) (arguments limit next scratch edit) state valid hword

end DynamicLexBFS.WordHashCommonBackendCPUAccepted

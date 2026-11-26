module
public import WordHashCommonBackendCPURejected
public import WordHashCommonBackendOwnedDispatch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDispatch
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

def run (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth)
    (next : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  match next with
  | none => WordHashCommonBackendCPURejected.run dataWidth state valid
  | some frame => WordHashCommonBackendCPUAccepted.run dataWidth base limit frame scratch edit state valid hword

def charge (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth)
    (next : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Nat :=
  match next with
  | none => WordHashCommonBackendCPURejected.charge dataWidth state valid
  | some frame => WordHashCommonBackendCPUAccepted.charge dataWidth base limit frame scratch edit state valid hword

def bound (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth)
    (next : Option (Frame dataWidth)) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  match next with
  | none => WordHashCommonROMNativeCall.allowance+1679
  | some frame => WordHashCommonBackendCPUAccepted.bound dataWidth base limit frame scratch edit physical

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth)
    (next : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (saved : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Spec dataWidth (run dataWidth base limit scratch edit next state valid hword) (WordHashCommonBackendOwnedDispatch.reference base limit scratch edit next physical)
      (WordHashCommonBackendOwnedDispatch.outputInput base limit scratch edit next physical) ∧ charge dataWidth base limit scratch edit next state valid hword≤bound dataWidth base limit scratch edit next physical := by
  cases next with
  | none => exact WordHashCommonBackendCPURejected.correct_cost dataWidth state valid view saved physical bank control cache owned
  | some frame => exact WordHashCommonBackendCPUAccepted.correct_cost dataWidth base limit frame scratch edit state valid hword view saved physical bank control cache owned

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (scratch : Packet dataWidth) (edit : WordHashResizeMode.Edit dataWidth)
    (next : Option (Frame dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit scratch edit next state valid hword).1 := by
  cases next with
  | none => exact WordHashCommonBackendCPURejected.valid_after dataWidth state valid
  | some frame => exact WordHashCommonBackendCPUAccepted.valid_after dataWidth base limit frame scratch edit state valid hword

end DynamicLexBFS.WordHashCommonBackendCPUDispatch

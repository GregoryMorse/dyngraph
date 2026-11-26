module
public import WordHashCommonBackendCPUCurrentFrameResult
public import WordHashCommonBackendOwnedFrameReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFrameReturn
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (enter : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  let read:=if enter then WordHashCommonBackendCPUCurrentFrameResult.run dataWidth .entered state valid else WordHashCommonBackendCPUFrameRead.run dataWidth state valid
  (read.1,some read.2)

def charge (dataWidth : Nat) (enter : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  if enter then WordHashCommonBackendCPUCurrentFrameResult.charge dataWidth .entered state valid else WordHashCommonBackendCPUFrameRead.charge dataWidth state valid

def reference (dataWidth : Nat) (enter : Bool) (physical : WordHashPhysicalControl.State dataWidth) :=
  if enter then let result:=WordHashCommonBackendOwnedCurrentFrameResult.reference .entered physical; (result.1,some result.2)
  else (physical,some (WordHashFlatABI.view physical.core.store).frame)

def bound (enter : Bool) : Nat := if enter then WordHashCommonROMNativeCall.allowance+2560 else 600

theorem correct_cost (dataWidth : Nat) (enter : Bool) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth enter state valid).1 input (reference dataWidth enter physical).1 ∧
      (run dataWidth enter state valid).2=(reference dataWidth enter physical).2 ∧ charge dataWidth enter state valid≤bound enter := by
  cases enter with
  | false =>
    have result:=WordHashCommonBackendCPUFrameRead.correct_cost dataWidth state valid view input physical bank control cache owned
    exact ⟨result.1,congrArg some result.2.1,result.2.2⟩
  | true =>
    have result:=WordHashCommonBackendCPUCurrentFrameResult.correct_cost dataWidth .entered state valid view input physical bank control cache owned
    exact ⟨result.1,congrArg some result.2.1,result.2.2⟩

theorem valid_after (dataWidth : Nat) (enter : Bool) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth enter state valid).1 := by
  cases enter with
  | false => exact WordHashCommonBackendCPUFrameRead.valid_after dataWidth state valid
  | true => exact WordHashCommonBackendCPUCurrentFrameResult.valid_after dataWidth .entered state valid

end DynamicLexBFS.WordHashCommonBackendCPUFrameReturn

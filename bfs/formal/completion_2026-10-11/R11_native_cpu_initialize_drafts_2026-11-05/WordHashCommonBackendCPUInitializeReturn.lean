module
public import WordHashCommonBackendCPUInitializePrepared
public import WordHashCommonBackendCPURawCaptured
public import WordHashCommonBackendOwnedInitializeReturn

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializeReturn
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUInitializePrepared.run WordHashCommonBackendCPUOwnedIngress.run WordHashCommonBackendCPURawCaptured.run

def prepared (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUInitializePrepared.run dataWidth frame state valid

def entered (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUOwnedIngress.run dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth frame state valid) (WordHashCommonBackendCPUInitializePrepared.incoming dataWidth frame state valid)

theorem entered_valid (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (entered dataWidth frame state valid) :=
  WordHashCommonBackendCPUOwnedIngress.valid_after dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth frame state valid)
    (WordHashCommonBackendCPUInitializePrepared.incoming dataWidth frame state valid) (WordHashCommonBackendCPUInitializePrepared.valid_after dataWidth frame state valid)

def run (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPURawCaptured.run dataWidth .returnOutput (entered dataWidth frame state valid) (entered_valid dataWidth frame state valid)

def charge (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInitializePrepared.charge dataWidth frame state+
    WordHashCommonBackendCPUOwnedIngress.charge dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth frame state valid)+
    WordHashCommonBackendCPURawCaptured.charge dataWidth .returnOutput (entered dataWidth frame state valid) (entered_valid dataWidth frame state valid)

def bound : Nat := WordHashCommonROMNativeCall.allowance+3476

theorem correct_cost (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth frame state valid) (WordHashCommonBackendOwnedInitializeReturn.outputInput frame input physical)
      (WordHashCommonBackendOwnedInitializeReturn.reference frame input physical) ∧ charge dataWidth frame state valid≤bound := by
  have preparation:=WordHashCommonBackendCPUInitializePrepared.correct_cost dataWidth frame state valid view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=preparation.1
  have ingress:=WordHashCommonBackendCPUOwnedIngress.correct_cost dataWidth WordHashCallerIngress.returnProgram (prepared dataWidth frame state valid)
    (WordHashCommonBackendCPUInitializePrepared.incoming dataWidth frame state valid) first input (WordHashCommonBackendOwnedInitializeInput.callInput frame input physical) physical b c k o preparation.2.1
  obtain ⟨second,sb,sc,sk,so⟩:=ingress.1
  have called:=WordHashCommonBackendCPURawCaptured.correct_cost dataWidth .returnOutput (entered dataWidth frame state valid) (entered_valid dataWidth frame state valid)
    second input (WordHashCommonBackendOwnedInitializeReturn.outputReference frame input physical) sb sc sk so
  have count:=ingress.2
  rw [WordHashReturnFrameSource.return_length] at count
  have scalar (a b c allowance : Nat) (ha : a≤1392) (hb : b≤27*15) (hc : c≤allowance+1679) : a+b+c≤allowance+3476 := by as_aux_lemma => omega
  exact ⟨called.1,scalar _ _ _ _ preparation.2.2 count called.2⟩

theorem valid_after (dataWidth : Nat) (frame : Frame dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth frame state valid) :=
  WordHashCommonBackendCPURawCaptured.valid_after dataWidth .returnOutput (entered dataWidth frame state valid) (entered_valid dataWidth frame state valid)

end DynamicLexBFS.WordHashCommonBackendCPUInitializeReturn

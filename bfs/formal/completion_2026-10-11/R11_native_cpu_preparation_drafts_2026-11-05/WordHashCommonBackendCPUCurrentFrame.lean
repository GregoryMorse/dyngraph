module
public import WordHashCommonBackendCPUCurrentFramePrepared

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCurrentFrame
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedCurrentFrameInput (Action caller callInput)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUCurrentFramePrepared.run WordHashCommonBackendCPUOwnedIngress.run WordHashCommonBackendCPURawCaller.run

def prepared (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUCurrentFramePrepared.run dataWidth action state valid
def entered (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUOwnedIngress.run dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth action state valid)
    (WordHashCommonBackendCPUCurrentFramePrepared.incoming dataWidth action state valid)

theorem entered_valid (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (entered dataWidth action state valid) :=
  WordHashCommonBackendCPUOwnedIngress.valid_after dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth action state valid)
    (WordHashCommonBackendCPUCurrentFramePrepared.incoming dataWidth action state valid) (WordHashCommonBackendCPUCurrentFramePrepared.valid_after dataWidth action state valid)

def run (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPURawCaller.run dataWidth (caller action) (entered dataWidth action state valid)

def charge (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUCurrentFramePrepared.charge dataWidth action state+
    WordHashCommonBackendCPUOwnedIngress.charge dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth action state valid)+
    WordHashCommonBackendCPURawCaller.charge dataWidth (caller action) (entered dataWidth action state valid)

theorem correct_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth action state valid) input (WordHashCommonBackendOwnedCurrentFrame.reference action physical) ∧ charge dataWidth action state valid≤WordHashCommonROMNativeCall.allowance+1960 := by
  have preparation:=WordHashCommonBackendCPUCurrentFramePrepared.correct_cost dataWidth action state valid view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=preparation.1
  have ingress:=WordHashCommonBackendCPUOwnedIngress.correct_cost dataWidth WordHashInteriorFrame.loadCode (prepared dataWidth action state valid)
    (WordHashCommonBackendCPUCurrentFramePrepared.incoming dataWidth action state valid) first input (callInput action input physical) physical b c k o preparation.2.1
  obtain ⟨second,sb,sc,sk,so⟩:=ingress.1
  have called:=WordHashCommonBackendCPURawCaller.correct_cost dataWidth (caller action) (entered dataWidth action state valid) second input
    (WordHashCommonBackendOwnedIngress.reference WordHashInteriorFrame.loadCode (callInput action input physical) physical) sb sc sk so
  have same : WordHashCommonBackendOwnedRawCaller.reference (caller action)
      (WordHashCommonBackendOwnedIngress.reference WordHashInteriorFrame.loadCode (callInput action input physical) physical)=
      WordHashCommonBackendOwnedCurrentFrame.reference action physical := by
    unfold WordHashCommonBackendOwnedRawCaller.reference WordHashCommonBackendOwnedIngress.reference WordHashCommonBackendOwnedCurrentFrame.reference
    rw [WordHashCommonBackendOwnedCurrentFrameInput.caller_code,WordHashCommonBackendOwnedCurrentFrameInput.ingress_exact]
    rfl
  rw [same] at called
  have count:=ingress.2
  rw [WordHashCommonBackendOwnedCurrentFrameInput.load_code_length] at count
  have scalar (a b c allowance : Nat) (ha : a≤1392) (hb : b≤27*19) (hc : c≤allowance+55) : a+b+c≤allowance+1960 := by as_aux_lemma => omega
  exact ⟨called.1,scalar _ _ _ _ preparation.2.2 count called.2⟩

theorem valid_after (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth action state valid) :=
  WordHashCommonBackendCPURawCaller.valid_after dataWidth (caller action) (entered dataWidth action state valid) (entered_valid dataWidth action state valid)

end DynamicLexBFS.WordHashCommonBackendCPUCurrentFrame

module
public import WordHashCommonBackendCPUOwnedFrame
public import WordHashCommonBackendOwnedSingleFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFrameFinish
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedFrameInput (Action)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedCapture.run dataWidth (WordHashCommonBackendCPUOwnedFrame.run dataWidth action state valid)
    (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth action state valid)

def profile (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth action state valid,(WordHashCommonBackendCPUOwnedFrame.profile dataWidth action state valid).2+
    (WordHashCommonBackendCPUOwnedCapture.profile dataWidth (WordHashCommonBackendCPUOwnedFrame.run dataWidth action state valid)
      (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth action state valid)).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth action state valid)
      (WordHashCommonBackendIncomingBuild.input (WordHashCommonBackendOwnedFrame.reference action input physical).core)
      (WordHashCommonBackendOwnedFrame.reference action input physical) ∧
      (profile dataWidth action state valid).2≤WordHashCommonROMNativeCall.allowance+3584 := by
  have frame:=WordHashCommonBackendCPUOwnedFrame.correct_cost dataWidth action state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=frame.1
  have captured:=WordHashCommonBackendCPUOwnedCapture.correct_cost dataWidth
    (WordHashCommonBackendCPUOwnedFrame.run dataWidth action state valid) (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth action state valid)
    middle input (WordHashCommonBackendOwnedFrame.reference action input physical) b c k o
  have scalar (first second allowance : Nat) (hf : first≤allowance+1960) (hs : second≤1624) : first+second≤allowance+3584 := by
    as_aux_lemma => omega
  exact ⟨captured.1,scalar _ _ _ frame.2 captured.2⟩

theorem valid_after (dataWidth : Nat) (action : Action) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth action state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth action state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFrameFinish

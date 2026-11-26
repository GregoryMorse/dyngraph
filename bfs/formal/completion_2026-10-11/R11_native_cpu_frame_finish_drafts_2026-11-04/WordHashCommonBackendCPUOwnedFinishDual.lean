module
public import WordHashCommonBackendCPUOwnedFrameFinish

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedFinishDual
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedFrameFinish.run dataWidth .normalize
    (WordHashCommonBackendCPUOwnedFrameFinish.run dataWidth .dual state valid)
    (WordHashCommonBackendCPUOwnedFrameFinish.valid_after dataWidth .dual state valid)

def profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth state valid,(WordHashCommonBackendCPUOwnedFrameFinish.profile dataWidth .dual state valid).2+
    (WordHashCommonBackendCPUOwnedFrameFinish.profile dataWidth .normalize
      (WordHashCommonBackendCPUOwnedFrameFinish.run dataWidth .dual state valid)
      (WordHashCommonBackendCPUOwnedFrameFinish.valid_after dataWidth .dual state valid)).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth state valid) (WordHashCommonBackendOwnedFinishDual.outputInput input physical)
      (WordHashCommonBackendOwnedFinishDual.reference input physical) ∧
      (profile dataWidth state valid).2≤2*WordHashCommonROMNativeCall.allowance+7168 := by
  have dual:=WordHashCommonBackendCPUOwnedFrameFinish.correct_cost dataWidth .dual state valid logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=dual.1
  have normalized:=WordHashCommonBackendCPUOwnedFrameFinish.correct_cost dataWidth .normalize
    (WordHashCommonBackendCPUOwnedFrameFinish.run dataWidth .dual state valid)
    (WordHashCommonBackendCPUOwnedFrameFinish.valid_after dataWidth .dual state valid)
    middle (WordHashCommonBackendOwnedFinishDual.installedInput input physical) (WordHashCommonBackendOwnedFinishDual.installed input physical) b c k o
  have scalar (first second allowance : Nat) (hf : first≤allowance+3584) (hs : second≤allowance+3584) : first+second≤2*allowance+7168 := by
    as_aux_lemma => omega
  exact ⟨normalized.1,scalar _ _ _ dual.2 normalized.2⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

theorem stored_core_and_frame (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.Outcome dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical.state)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth state valid).val.core.memory (WordHashPhysicalCore.finishDual input.frame physical).core ∧
      (WordHashCommonBackendOwnedFinishDual.outputInput input physical.state).frame=(WordHashPhysicalCore.finishDual input.frame physical).frame := by
  obtain ⟨following,b,c,_,_⟩:=(correct_cost dataWidth state valid logical input physical.state bank control cache owned).1
  have core:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [WordHashCommonBackendOwnedFinishDual.reference_core dataWidth input physical] at core
  exact ⟨core,WordHashCommonBackendOwnedFinishDual.reference_frame dataWidth input physical⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedFinishDual

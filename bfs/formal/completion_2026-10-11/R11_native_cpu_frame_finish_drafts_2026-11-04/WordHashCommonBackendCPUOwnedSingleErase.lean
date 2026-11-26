module
public import WordHashCommonBackendCPUOwnedFinishDual
public import WordHashCommonBackendOwnedSingleErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedSingleErase
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedDualSuccess (retainedKey)
open WordHashCommonBackendOwnedSingleBindings (removed removedInput)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  (WordHashCommonBackendCPUOwnedFrameFinish.run dataWidth .single
    (WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey state valid hword)
    (WordHashCommonBackendCPUOwnedControlErase.valid_after dataWidth base false retainedKey state valid hword),true)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUOwnedControlErase.profile dataWidth base false retainedKey state valid hword).2+
    (WordHashCommonBackendCPUOwnedFrameFinish.profile dataWidth .single
      (WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey state valid hword)
      (WordHashCommonBackendCPUOwnedControlErase.valid_after dataWidth base false retainedKey state valid hword)).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedControlErase.bound dataWidth base false retainedKey input physical+WordHashCommonROMNativeCall.allowance+3584

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits WordHashCommonBackendCPULookupLoop.factor
  WordHashCommonBackendCPUOwnedControlErase.run WordHashCommonBackendCPUOwnedControlErase.profile WordHashCommonBackendCPUOwnedControlErase.bound
  WordHashCommonBackendCPUOwnedFrameFinish.run WordHashCommonBackendCPUOwnedFrameFinish.profile

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedSingleErase.outputInput base input physical)
      (WordHashCommonBackendOwnedSingleFrame.reference (removedInput base input physical) (removed base input physical)) ∧
      (run dataWidth base state valid hword).2=(WordHashCommonBackendOwnedSingleErase.reference base input physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have erased:=WordHashCommonBackendCPUOwnedControlErase.correct_cost dataWidth base false retainedKey state valid hword logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=erased.1
  have finished:=WordHashCommonBackendCPUOwnedFrameFinish.correct_cost dataWidth .single
    (WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey state valid hword)
    (WordHashCommonBackendCPUOwnedControlErase.valid_after dataWidth base false retainedKey state valid hword)
    middle (removedInput base input physical) (removed base input physical) b c k o
  have scalar (first second eraseBound allowance : Nat) (hf : first≤eraseBound) (hs : second≤allowance+3584) :
      first+second≤eraseBound+allowance+3584 := by as_aux_lemma => omega
  exact ⟨finished.1,rfl,scalar _ _ _ _ erased.2 finished.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

theorem stored_core_and_frame (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base state valid hword).1.val.core.memory
      (WordHashCommonBackendOwnedSingleErase.reference base input physical).core ∧
      (WordHashCommonBackendOwnedSingleErase.outputInput base input physical).frame=(WordHashCommonBackendOwnedSingleErase.reference base input physical).frame := by
  obtain ⟨following,b,c,_,_⟩:=(correct_cost dataWidth base state valid hword logical input physical bank control cache owned).1
  have core:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [WordHashCommonBackendOwnedSingleBindings.erase_finish_core dataWidth base input physical] at core
  exact ⟨core,WordHashCommonBackendOwnedSingleBindings.erase_finish_frame dataWidth base input physical⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedSingleErase

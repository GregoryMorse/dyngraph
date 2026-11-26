module
public import WordHashCommonBackendCPUOwnedDualGuard
public import WordHashCommonBackendOwnedSinglePut

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedSinglePut
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue)
open WordHashCommonBackendOwnedSingleBindings (placed)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  let inserted:=WordHashCommonBackendCPUOwnedControlPut.run dataWidth base false retainedKey retainedValue state valid hword
  let insertedValid:=WordHashCommonBackendCPUOwnedControlPut.valid_after dataWidth base false retainedKey retainedValue state valid hword
  let checked:=WordHashCommonBackendCPUOwnedDualGuard.run dataWidth inserted
  (WordHashCommonBackendCPUOwnedFrameFinish.run dataWidth .single checked.1
    (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth inserted insertedValid),!checked.2)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  let inserted:=WordHashCommonBackendCPUOwnedControlPut.run dataWidth base false retainedKey retainedValue state valid hword
  let insertedValid:=WordHashCommonBackendCPUOwnedControlPut.valid_after dataWidth base false retainedKey retainedValue state valid hword
  let checked:=WordHashCommonBackendCPUOwnedDualGuard.run dataWidth inserted
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUOwnedControlPut.profile dataWidth base false retainedKey retainedValue state valid hword).2+
    WordHashCommonBackendCPUOwnedDualGuard.charge dataWidth inserted+
    (WordHashCommonBackendCPUOwnedFrameFinish.profile dataWidth .single checked.1
      (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth inserted insertedValid)).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedControlPut.bound dataWidth base false retainedKey retainedValue input physical+117+WordHashCommonROMNativeCall.allowance+3584

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor
  WordHashCommonBackendCPUOwnedControlPut.run WordHashCommonBackendCPUOwnedControlPut.profile WordHashCommonBackendCPUOwnedControlPut.bound
  WordHashCommonBackendCPUOwnedDualGuard.run WordHashCommonBackendCPUOwnedDualGuard.charge
  WordHashCommonBackendCPUOwnedFrameFinish.run WordHashCommonBackendCPUOwnedFrameFinish.profile

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedSinglePut.outputInput base input physical)
      (WordHashCommonBackendOwnedSingleFrame.reference input (placed base input physical)) ∧
      (run dataWidth base state valid hword).2=(WordHashCommonBackendOwnedSinglePut.reference base input physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have inserted:=WordHashCommonBackendCPUOwnedControlPut.correct_cost dataWidth base false retainedKey retainedValue state valid hword view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=inserted.1
  have checked:=WordHashCommonBackendCPUOwnedDualGuard.correct_cost dataWidth
    (WordHashCommonBackendCPUOwnedControlPut.run dataWidth base false retainedKey retainedValue state valid hword) middle input (placed base input physical) b c k o
  obtain ⟨next,nb,nc,nk,no⟩:=checked.1
  have finished:=WordHashCommonBackendCPUOwnedFrameFinish.correct_cost dataWidth .single
    (WordHashCommonBackendCPUOwnedDualGuard.run dataWidth (WordHashCommonBackendCPUOwnedControlPut.run dataWidth base false retainedKey retainedValue state valid hword)).1
    (WordHashCommonBackendCPUOwnedDualGuard.valid_after dataWidth _ (WordHashCommonBackendCPUOwnedControlPut.valid_after dataWidth base false retainedKey retainedValue state valid hword))
    next input (placed base input physical) nb nc nk no
  have accepted:=(congrArg Bool.not checked.2.1).trans (WordHashCommonBackendOwnedSingleBindings.put_accepted dataWidth base input physical)
  have scalar (first guard last amount allowance : Nat) (hf : first≤amount) (hg : guard≤117) (hl : last≤allowance+3584) :
      first+guard+last≤amount+117+allowance+3584 := by as_aux_lemma => omega
  exact ⟨finished.1,accepted,scalar _ _ _ _ _ inserted.2 checked.2.2 finished.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

theorem stored_core_and_frame (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base state valid hword).1.val.core.memory
      (WordHashCommonBackendOwnedSinglePut.reference base input physical).core ∧
      (WordHashCommonBackendOwnedSinglePut.outputInput base input physical).frame=(WordHashCommonBackendOwnedSinglePut.reference base input physical).frame := by
  obtain ⟨following,b,c,_,_⟩:=(correct_cost dataWidth base state valid hword view input physical bank control cache owned).1
  have core:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [WordHashCommonBackendOwnedSingleBindings.put_finish_core dataWidth base input physical] at core
  exact ⟨core,WordHashCommonBackendOwnedSingleBindings.put_finish_frame dataWidth base input physical⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedSinglePut

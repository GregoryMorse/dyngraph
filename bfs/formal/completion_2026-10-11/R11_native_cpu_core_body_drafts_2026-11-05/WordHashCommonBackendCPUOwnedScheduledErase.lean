module
public import WordHashCommonBackendCPUOwnedScheduledPut
public import WordHashCommonBackendOwnedScheduledErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedScheduledErase
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedScheduledErase (erased afterInput)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUFlow.append (WordHashCommonBackendCPUOwnedBatch.run dataWidth base hword 4)
    (WordHashCommonBackendCPUOwnedEraseBoth.run dataWidth base state valid hword,true)
    (WordHashCommonBackendCPUOwnedEraseBoth.valid_after dataWidth base state valid hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base state valid hword,WordHashCommonBackendCPUFlow.appendCost
    (fun state valid=>(WordHashCommonBackendCPUOwnedBatch.profile dataWidth base hword 4 state valid).2)
    (WordHashCommonBackendCPUOwnedEraseBoth.run dataWidth base state valid hword,true)
    (WordHashCommonBackendCPUOwnedEraseBoth.valid_after dataWidth base state valid hword)
    (WordHashCommonBackendCPUOwnedEraseBoth.profile dataWidth base state valid hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedEraseBoth.bound dataWidth base input physical+
    WordHashCommonBackendCPUOwnedBatch.bound dataWidth base 4 (afterInput base input physical) (erased base input physical)

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedScheduledErase.outputInput base input physical)
      (WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet input.value physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashPhysicalSchedule.erase base.val input.limit input.frame input.packet input.value physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have removed:=WordHashCommonBackendCPUOwnedEraseBoth.correct_cost dataWidth base state valid hword view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=removed.1
  have batch:=WordHashCommonBackendCPUOwnedBatch.correct_cost dataWidth base hword 4 (WordHashCommonBackendCPUOwnedEraseBoth.run dataWidth base state valid hword)
    (WordHashCommonBackendCPUOwnedEraseBoth.valid_after dataWidth base state valid hword) middle (afterInput base input physical) (erased base input physical) b c k o
  have result : Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedScheduledErase.outputInput base input physical)
      (WordHashCommonBackendOwnedScheduledErase.reference base input physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashCommonBackendOwnedScheduledErase.reference base input physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := ⟨batch.1,rfl,Nat.add_le_add removed.2 batch.2⟩
  rw [WordHashCommonBackendOwnedScheduledErase.reference_exact dataWidth base input physical hword] at result
  exact result

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedScheduledErase

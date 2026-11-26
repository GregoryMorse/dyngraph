module
public import WordHashCommonBackendCPUOwnedControlErase
public import WordHashCommonBackendOwnedEraseBoth

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedEraseBoth
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashCommonBackendOwnedDualSuccess (retainedKey)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedControlErase.run dataWidth base true retainedKey
    (WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey state valid hword)
    (WordHashCommonBackendCPUOwnedControlErase.valid_after dataWidth base false retainedKey state valid hword) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUOwnedControlErase.profile dataWidth base false retainedKey state valid hword).2+
    (WordHashCommonBackendCPUOwnedControlErase.profile dataWidth base true retainedKey
      (WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey state valid hword)
      (WordHashCommonBackendCPUOwnedControlErase.valid_after dataWidth base false retainedKey state valid hword) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedControlErase.bound dataWidth base false retainedKey input physical+
    WordHashCommonBackendCPUOwnedControlErase.bound dataWidth base true retainedKey
      (WordHashCommonBackendOwnedEraseBoth.firstInput base input physical) (WordHashCommonBackendOwnedEraseBoth.first base input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedProtectedUnlink.visits WordHashCommonBackendCPULookupLoop.factor

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base state valid hword) (WordHashCommonBackendOwnedEraseBoth.outputInput base input physical)
      (WordHashPhysicalControl.eraseBoth base.val input.limit input.frame input.packet input.value physical).state ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have first:=WordHashCommonBackendCPUOwnedControlErase.correct_cost dataWidth base false retainedKey state valid hword logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have second:=WordHashCommonBackendCPUOwnedControlErase.correct_cost dataWidth base true retainedKey
    (WordHashCommonBackendCPUOwnedControlErase.run dataWidth base false retainedKey state valid hword)
    (WordHashCommonBackendCPUOwnedControlErase.valid_after dataWidth base false retainedKey state valid hword) hword
    middle (WordHashCommonBackendOwnedEraseBoth.firstInput base input physical) (WordHashCommonBackendOwnedEraseBoth.first base input physical) b c k o
  have result:=second.1
  change Result dataWidth _ _ (WordHashCommonBackendOwnedEraseBoth.reference base input physical) at result
  rw [WordHashCommonBackendOwnedEraseBoth.reference_exact] at result
  exact ⟨result,Nat.add_le_add first.2 second.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨logical,bank,cache,input,physical,control,owned⟩ hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedEraseBoth

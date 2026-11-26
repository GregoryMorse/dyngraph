module
public import WordHashCommonBackendCPUOwnedDualAfterPut
public import WordHashCommonBackendOwnedDual

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedDual
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedDualSuccess (retainedKey retainedValue)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUOwnedDualAfterPut.run dataWidth base
    (WordHashCommonBackendCPUOwnedRawControlPut.run dataWidth base true retainedKey retainedValue state valid hword)
    (WordHashCommonBackendCPUOwnedRawControlPut.valid_after dataWidth base true retainedKey retainedValue state valid hword) hword

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : (Live dataWidth × Bool) × Nat :=
  (run dataWidth base state valid hword,(WordHashCommonBackendCPUOwnedRawControlPut.profile dataWidth base true retainedKey retainedValue state valid hword).2+
    (WordHashCommonBackendCPUOwnedDualAfterPut.profile dataWidth base
      (WordHashCommonBackendCPUOwnedRawControlPut.run dataWidth base true retainedKey retainedValue state valid hword)
      (WordHashCommonBackendCPUOwnedRawControlPut.valid_after dataWidth base true retainedKey retainedValue state valid hword) hword).2)

def bound (dataWidth : Nat) (base : Word dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedRawControlPut.bound dataWidth base true retainedKey retainedValue input physical+
    WordHashCommonBackendCPUOwnedDualAfterPut.bound dataWidth base input (WordHashCommonBackendOwnedDual.placed base input physical)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor WordHashCommonBackendCPUOwnedProtectedUnlink.visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base state valid hword).1 (WordHashCommonBackendOwnedDual.outputInput base input physical)
      (WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).state ∧
      (run dataWidth base state valid hword).2=(WordHashPhysicalControl.dual base.val input.limit input.frame input.packet input.value input.next physical).accepted ∧
      (profile dataWidth base state valid hword).2≤bound dataWidth base input physical := by
  have inserted:=WordHashCommonBackendCPUOwnedRawControlPut.correct_cost dataWidth base true retainedKey retainedValue state valid hword view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=inserted.1
  have finished:=WordHashCommonBackendCPUOwnedDualAfterPut.correct_cost dataWidth base
    (WordHashCommonBackendCPUOwnedRawControlPut.run dataWidth base true retainedKey retainedValue state valid hword)
    (WordHashCommonBackendCPUOwnedRawControlPut.valid_after dataWidth base true retainedKey retainedValue state valid hword) hword
    middle input (WordHashCommonBackendOwnedDual.placed base input physical) b c k o
  change Result dataWidth _ _ (WordHashCommonBackendOwnedDual.reference base input physical).state ∧
    _=(WordHashCommonBackendOwnedDual.reference base input physical).accepted ∧ _ at finished
  rw [WordHashCommonBackendOwnedDual.reference_exact] at finished
  exact ⟨finished.1,finished.2.1,Nat.add_le_add inserted.2 finished.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base state valid hword).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base state ⟨view,bank,cache,input,physical,control,owned⟩ hword view input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedDual
